import AdS4CFT3.ThermalHairPolarDynamicCanonicalFlow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Canonical velocity of an arbitrary admissible physical first jet

The canonical derivative formulas only use first-order background
and original field jets at one radius. They therefore apply to
any local path with specified physical tangent and diagonal
constraint at that point, even when the path is a finite affine
test curve rather than an integrated solution. This eliminates
the need to assume a spanning wave family merely to establish
Hamiltonian matrix symmetry at a cut.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Set Filter Complex
open scoped Topology

variable {R : ℝ} {d s Z p b mass : ℝ→ℂ} {γ lam z : ℂ}

theorem local_coordinate_jets (G : PhysicalJets (lam:=lam) R d s Z p b γ)
    {w : ℝ→Cell} {r : ℝ} (hr : R<r)
    (W : ∀i,HasDerivAt (fun t=>w t i)
      (velocity r (d r) (s r) (Z r) (p r) (b r) (mass r) γ lam z (w r) i) r):
    HasDerivAt (fun t=>(curve s p z w t).grav)
      (gravVelocity r (d r) (s r) (Z r) (p r) (b r) (mass r) γ lam z (w r)) r ∧
    HasDerivAt (fun t=>(curve s p z w t).scalar)
      (scalarVelocity r (d r) (s r) (Z r) (p r) (b r) (mass r) γ lam z (w r)) r:=by
  have j:HasDerivAt (fun r : ℝ=>(r:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  constructor
  · have H:=((j.fun_mul (W 2)).fun_sub (((G.speed r hr).fun_mul (W 1)).div_const (2*z)))
    convert H using 1 <;> dsimp [curve,read,gravVelocity] <;> ring
  · have H:=(W 3).fun_sub ((j.fun_mul (G.gradient r hr)).fun_mul (W 2))
    convert H using 1 <;> dsimp [curve,read,scalarVelocity] <;> ring

theorem local_momentum_jets (G : PhysicalJets (lam:=lam) R d s Z p b γ)
    (S : SmoothBackground R d s Z p b) {w : ℝ→Cell} {r : ℝ} (hr : R<r)
    (W : ∀i,HasDerivAt (fun t=>w t i)
      (velocity r (d r) (s r) (Z r) (p r) (b r) (mass r) γ lam z (w r) i) r):
    HasDerivAt (gravMomentumCurve d s Z p b γ lam z w)
      (gravMomentumVelocity d s Z p b mass γ lam z r (w r)) r ∧
    HasDerivAt (scalarMomentumCurve d s Z p b γ lam z w)
      (scalarMomentumVelocity d s Z p b mass γ lam z r (w r)) r:=by
  obtain ⟨A,B,C,D,K⟩:=coefficient_differentiable (z:=z) G S hr
  have area:=W 2
  have matter:=(local_coordinate_jets G hr W).2
  have normal:=W 4
  constructor
  · have j:=((A.hasDerivAt.fun_mul area).fun_add (B.hasDerivAt.fun_mul matter)).fun_add
      (C.hasDerivAt.fun_mul normal)
    change HasDerivAt (fun t=>coeffA d s Z p b γ lam t*w t 2+
      coeffB d s Z p b γ lam z t*(curve s p z w t).scalar+coeffC d s Z p γ lam t*w t 4) _ r
    apply j.congr_deriv
    dsimp only [gravMomentumVelocity,curve,read];ring
  · have j:=(K.hasDerivAt.fun_mul normal).fun_sub (D.hasDerivAt.fun_mul area)
    change HasDerivAt (fun t=>coeffK d s Z p γ lam t*w t 4-coeffD d s Z p b γ lam t*w t 2) _ r
    exact j

theorem canonical_local_flow (G : PhysicalJets (lam:=lam) R d s Z p b γ)
    (S : SmoothBackground R d s Z p b) {w : ℝ→Cell} {r : ℝ} (hr : R<r)
    (W : ∀i,HasDerivAt (fun t=>w t i)
      (velocity r (d r) (s r) (Z r) (p r) (b r) (mass r) γ lam z (w r) i) r)
    (D : diagonal r (d r) (s r) (Z r) (p r) (b r) γ lam z (w r)=0)
    (gn : γ≠0) (ln : lam≠0) (l2 : lam+2≠0) (zn : z≠0) (dn : d r≠0):
    HasDerivAt (phaseCurve d s Z p b γ lam z w)
      (physicalCanonicalRHS d s Z p b mass γ lam z r (phaseCurve d s Z p b γ lam z w r)) r:=by
  have rn:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (G.background.radius.trans hr).ne'
  have sn:=G.background.positiveSpeed r hr
  have tn:=G.chartTotal r hr
  have dt:=determinant_nonzero (r:=(r:ℂ)) (s:=s r) (Z:=Z r) (p:=p r) (b:=b r) dn gn ln l2 tn
  have e:decodeCell r (d r) (s r) (Z r) (p r) (b r) γ lam z (phaseCurve d s Z p b γ lam z w r)=w r:=
    encoded_physical_inverse rn sn zn tn dt D
  unfold physicalCanonicalRHS
  dsimp only
  rw [e]
  obtain ⟨A,B⟩:=local_coordinate_jets G hr W
  obtain ⟨C,E⟩:=local_momentum_jets G S hr W
  apply hasDerivAt_pi.mpr
  intro i;fin_cases i
  · exact A
  · exact B
  · exact C
  · exact E

#print axioms local_coordinate_jets
#print axioms canonical_local_flow
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
