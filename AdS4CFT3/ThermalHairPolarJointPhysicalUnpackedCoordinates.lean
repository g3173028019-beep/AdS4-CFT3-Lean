import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.Algebra.Field
import Mathlib.Tactic

/-! # Recover ordinary physical coefficients from the compact zero-angle coordinates

In the actual joint compact chart the seven entries are
(d,S/r²,r Z−2S,r²p,rV′,r⁻²,V″). At each strictly
positive finite areal radius one can recover all ordinary
physical coefficients by algebra alone. This separates
small joint-continuity arguments from the much larger
original on-shell background dependency tree.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Filter
open scoped Topology

variable {X:Type*} [TopologicalSpace X] {x0:X}

structure JointOrdinaryPhysicalCoordinates (r d S Z p B M:X→ℝ) (x0:X):Prop where
  radius : ContinuousAt r x0
  lapse : ContinuousAt d x0
  speed : ContinuousAt S x0
  redshift : ContinuousAt Z x0
  gradient : ContinuousAt p x0
  force : ContinuousAt B x0
  mass : ContinuousAt M x0

theorem compact_zero_angle_to_ordinary_joint_continuity
    (r d S Z p B M:X→ℝ) (R:ContinuousAt r x0) (rn:r x0≠0)
    (C:ContinuousAt (fun x=>(![d x,S x/(r x)^2,r x*Z x-2*S x,(r x)^2*p x,r x*B x,(r x)⁻¹^2,M x]:Fin 7→ℝ)) x0):
    JointOrdinaryPhysicalCoordinates r d S Z p B M x0:=by
  have rpos:∀ᶠ x in 𝓝 x0,r x≠0:=R.eventually (isOpen_ne.mem_nhds rn)
  have d0:=((continuous_apply 0).continuousAt.comp C:ContinuousAt d x0)
  have F:=((continuous_apply 1).continuousAt.comp C:ContinuousAt (fun x=>S x/(r x)^2) x0)
  have L:=((continuous_apply 2).continuousAt.comp C:ContinuousAt (fun x=>r x*Z x-2*S x) x0)
  have G:=((continuous_apply 3).continuousAt.comp C:ContinuousAt (fun x=>(r x)^2*p x) x0)
  have Q:=((continuous_apply 4).continuousAt.comp C:ContinuousAt (fun x=>r x*B x) x0)
  have m0:=((continuous_apply 6).continuousAt.comp C:ContinuousAt M x0)
  have s0:ContinuousAt S x0:=by
    apply ((R.pow 2).mul F).congr_of_eventuallyEq
    filter_upwards [rpos] with x hx
    change S x=r x^2*(S x/(r x)^2)
    field_simp [hx]
  have z0:ContinuousAt Z x0:=by
    apply ((L.add (continuousAt_const.mul s0)).div R rn).congr_of_eventuallyEq
    filter_upwards [rpos] with x hx
    change Z x=(r x*Z x-2*S x+2*S x)/r x
    field_simp [hx];ring
  have p0:ContinuousAt p x0:=by
    apply (G.div (R.pow 2) (pow_ne_zero 2 rn)).congr_of_eventuallyEq
    filter_upwards [rpos] with x hx
    change p x=(r x)^2*p x/(r x)^2
    field_simp [hx]
  have b0:ContinuousAt B x0:=by
    apply (Q.div R rn).congr_of_eventuallyEq
    filter_upwards [rpos] with x hx
    change B x=r x*B x/r x
    field_simp [hx]
  exact ⟨R,d0,s0,z0,p0,b0,m0⟩

#print axioms compact_zero_angle_to_ordinary_joint_continuity
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
