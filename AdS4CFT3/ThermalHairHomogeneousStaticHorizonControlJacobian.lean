import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Actual co-moving horizon controls versus fixed-areal-radius Jacobi seeds

A static family is usually labelled by the actual
horizon radius and scalar value at that moving horizon,
whereas the forced static Jacobi problem uses the
Eulerian scalar tip value and the independent conserved
thermal charge. Differentiation of the actual moving
scalar tip gives δφ_H=a+p_H δR. The true conserved
charge has J=kRδR/2. Thus these are exactly equivalent
linear coordinates at a nonextremal radius. This
identification does not presume the existence of a
global nonlinear family or parameterize all static
solutions beyond the given regular physical chart.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter
open scoped Topology

theorem moving_horizon_scalar_chain
    {Φ:ℝ×ℝ→ℝ} {rH:ℝ→ℝ} {t R a p δR:ℝ}
    (r0:rH t=R) (r1:HasDerivAt rH δR t)
    (joint:HasFDerivAt Φ (a • ContinuousLinearMap.fst ℝ ℝ ℝ+p • ContinuousLinearMap.snd ℝ ℝ ℝ) (t,R)):
    HasDerivAt (fun x=>Φ (x,rH x)) (a+p*δR) t:=by
  have curve:HasDerivAt (fun x:ℝ=>(x,rH x)) (1,δR) t:=(hasDerivAt_id' t).prodMk r1
  have H:HasFDerivAt Φ (a • ContinuousLinearMap.fst ℝ ℝ ℝ+p • ContinuousLinearMap.snd ℝ ℝ ℝ) (t,rH t):=by
    rwa [r0]
  simpa [Function.comp_def,smul_eq_mul] using H.comp_hasDerivAt t curve

theorem moving_horizon_regular_gravity_chain
    {K:ℝ×ℝ→ℝ} {rH:ℝ→ℝ} {t R fixed slope δR:ℝ}
    (r0:rH t=R) (r1:HasDerivAt rH δR t)
    (joint:HasFDerivAt K (fixed • ContinuousLinearMap.fst ℝ ℝ ℝ+slope • ContinuousLinearMap.snd ℝ ℝ ℝ) (t,R)):
    HasDerivAt (fun x=>K (x,rH x)) (fixed+slope*δR) t:=
  moving_horizon_scalar_chain r0 r1 joint

def horizonControlsToJacobi (R k p:ℝ) (δφ δR:ℝ):ℝ×ℝ:=
  (δφ-p*δR,k*R*δR/2)
def jacobiToHorizonControls (R k p:ℝ) (a J:ℝ):ℝ×ℝ:=
  (a+p*(2*J/(k*R)),2*J/(k*R))

theorem jacobi_horizon_controls_inverse {R k p:ℝ} (Rn:R≠0) (kn:k≠0) (a J:ℝ):
    horizonControlsToJacobi R k p (jacobiToHorizonControls R k p a J).1
      (jacobiToHorizonControls R k p a J).2=(a,J):=by
  unfold horizonControlsToJacobi jacobiToHorizonControls
  apply Prod.ext
  · dsimp
    ring
  · dsimp
    field_simp [Rn,kn] <;> ring

theorem horizon_jacobi_controls_inverse {R k p:ℝ} (Rn:R≠0) (kn:k≠0) (δφ δR:ℝ):
    jacobiToHorizonControls R k p (horizonControlsToJacobi R k p δφ δR).1
      (horizonControlsToJacobi R k p δφ δR).2=(δφ,δR):=by
  unfold horizonControlsToJacobi jacobiToHorizonControls
  apply Prod.ext <;> dsimp <;> field_simp [Rn,kn] <;> ring

theorem horizon_jacobi_controls_unique {R k p:ℝ} (Rn:R≠0) (kn:k≠0) {a J δφ δR:ℝ}
    (H:horizonControlsToJacobi R k p δφ δR=(a,J)):
    (δφ,δR)=jacobiToHorizonControls R k p a J:=by
  have E:=horizon_jacobi_controls_inverse (p:=p) Rn kn δφ δR
  rw [H] at E
  exact E.symm

theorem actual_moving_horizon_control_match
    {Φ:ℝ×ℝ→ℝ} {rH:ℝ→ℝ} {t R k a p δR δφ J:ℝ}
    (r0:rH t=R) (r1:HasDerivAt rH δR t)
    (joint:HasFDerivAt Φ (a • ContinuousLinearMap.fst ℝ ℝ ℝ+p • ContinuousLinearMap.snd ℝ ℝ ℝ) (t,R))
    (δ:HasDerivAt (fun x=>Φ (x,rH x)) δφ t) (charge:J=k*R*δR/2):
    horizonControlsToJacobi R k p δφ δR=(a,J):=by
  have E:=δ.unique (moving_horizon_scalar_chain r0 r1 joint)
  unfold horizonControlsToJacobi
  rw [E,charge]
  apply Prod.ext <;> dsimp <;> ring

theorem actual_hawking_temperature_path_jet
    {K:ℝ×ℝ→ℝ} {rH:ℝ→ℝ} {t R fixed slope δR:ℝ}
    (r0:rH t=R) (r1:HasDerivAt rH δR t)
    (joint:HasFDerivAt K (fixed • ContinuousLinearMap.fst ℝ ℝ ℝ+slope • ContinuousLinearMap.snd ℝ ℝ ℝ) (t,R)):
    HasDerivAt (fun x=>K (x,rH x)/(4*Real.pi)) ((fixed+slope*δR)/(4*Real.pi)) t:=
  (moving_horizon_regular_gravity_chain r0 r1 joint).div_const _

#print axioms moving_horizon_scalar_chain
#print axioms actual_moving_horizon_control_match
end AdS4CFT3.Scalar.Thermal.Homogeneous
