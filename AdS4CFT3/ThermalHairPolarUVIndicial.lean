import AdS4CFT3.ThermalHairPolarUVNormalForm
import AdS4CFT3.ThermalHairShearOrderedBackground
import AdS4CFT3.ThermalHairStationTangent

/-!
# The actual AdS indicial operator of the coupled nonuniform polar system

In particular the angular redshift quotient tends to 2. This is derived
from the angular Einstein equation and the BF background scalar falloff,
not by differentiating an asymptotic equivalence S ~ r². The unitary
boundary normalization then gives the BF Jordan block and the gravitational
conformal source. No assertion on an arbitrary solution's full expansion
is inferred merely from the leading matrix.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Hamilton Set Filter
open scoped Topology

def lead (w : Vec) : Vec :=
  ![-w 0,-2*w 1,w 0/2,w 4,-(9/4)*w 3-3*w 4]

def jordan (w : Vec) : Vec := ![w 0,w 1,w 2+w 0/2,w 3,w 4+(3/2)*w 3]

theorem tip_matrix (γ lam z : ℂ) (w : Vec) : euler 0 1 1 2 0 0 (-(9/4)) γ lam z w=lead w := by
  funext i;fin_cases i <;> dsimp [euler,slope,lead] <;> ring

theorem jordan_relations (w : Vec) :
    jordan (lead w)= ![-jordan w 0,-2*jordan w 1,0,
      -(3/2)*jordan w 3+jordan w 4,-(3/2)*jordan w 4] := by
  funext i;fin_cases i <;> dsimp [jordan,lead] <;> ring

theorem scaled_redshift {g γ R : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    {r : ℝ} (e : R<r) :
    qOrbitSlope D S r/r= -D r*qPolarMultiplier g γ φ r-D r/r^2-S r/r^2+
      γ*(S r/r^2)*(r*deriv φ r)^2 := by
  have h:=A.angular r e
  unfold qOrbitSlope;rw [A.logLapse r e]
  field_simp [(A.radius.trans e).ne'];linear_combination h

theorem redshift_uv {g γ R μ : ℝ} {D S φ : ℝ→ℝ} {v : QBFTrace} (A : QPolarBackData g γ R D S φ)
    (d : Tendsto D atTop (𝓝 1)) (s : Tendsto (fun r=>S r/r^2) atTop (𝓝 1)) (m : 0<μ)
    (B : QBFScalarTraceAt μ φ v) : Tendsto (fun r=>qOrbitSlope D S r/r) atTop (𝓝 2) := by
  have p:=B.field_vanish m
  have b:=B.slopefield_vanish m
  have pot:Tendsto (qPolarMultiplier g γ φ) atTop (𝓝 (-3)):=by
    have U:Continuous (fun y : ℝ=> -3+2*γ*qPotential g y):=by unfold qPotential;fun_prop
    change Tendsto (fun r=> -3+2*γ*qPotential g (φ r)) atTop (𝓝 (-3))
    simpa [Function.comp_def,qPotential] using (U.tendsto 0).comp p
  have x:=tendsto_inv_atTop_zero (𝕜:=ℝ)
  have term:=(((d.neg.mul pot).sub (d.mul (x.pow 2))).sub s).add ((s.const_mul γ).mul (b.pow 2))
  apply (show Tendsto (fun r : ℝ=> -D r*qPolarMultiplier g γ φ r-D r*(r⁻¹)^2-S r/r^2+
      γ*(S r/r^2)*(qBFHairSlope φ r)^2) atTop (𝓝 2) by convert term using 1 <;> norm_num).congr'
  filter_upwards [eventually_gt_atTop R] with r e
  rw [scaled_redshift A e];unfold qBFHairSlope;ring

#print axioms redshift_uv
#print axioms jordan_relations
end AdS4CFT3.Scalar.Thermal.Polar.UV
