import AdS4CFT3.DiskQESAngularStateForceModalWeakODE
import AdS4CFT3.DiskQESAngularWeakModalLocalIntegrability
import AdS4CFT3.DiskQESLocalScalarWeakPrimitive

/-!
# Actual local weak scalar state response system on compact radial strips
The measured height and slope moments satisfy the
one-dimensional weak derivative relation. The state force
is an arbitrary L² class, so its true phase-projected
flux weak derivative is locally L¹, allowing the actual
absolutely continuous radial flux representation rather
than incorrectly assuming a classical second derivative.
-/
noncomputable section
open Real Set Filter MeasureTheory Function
open scoped Topology Interval ContDiff
namespace AdS4CFT3.DiskQES.Angular
set_option maxHeartbeats 800000
open Harmonic

theorem actual_local_weak_height_mode_system {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀)
    {u : DiskEnergyHilbert} (U : u∈physicalGradientClosure) (q : ℕ) (β : ℝ)
    {r s : ℝ} (R : 0<r) (RS : r<s) (S : s<1):
    ScalarWeakDerivativeOn r s (weakPointwiseCosMoment (physicalClosureHeight H U) q β)
      (weakPointwiseCosMoment (weakUnweightedR u) q β) := by
  let z:=physicalClosureHeight H U
  let f:=weakPointwiseCosMoment z q β
  let g:=weakPointwiseCosMoment (weakUnweightedR u) q β
  have FI:IntervalIntegrable f volume r s:=compact_cos_moment_interval_integrable RS.le
    ((Lp.memLp z).mono_measure (compact_green_measure_le R S)) q β
  have GI:IntervalIntegrable g volume r s:=compact_cos_moment_interval_integrable RS.le
    (weak_unweighted_radial_local_memLp u R RS S) q β
  refine ⟨FI,GI,?_⟩
  intro η E K T
  let r₀:=r/2
  let s₀:=(s+1)/2
  have R0:0<r₀:=by dsimp [r₀];linarith only [R]
  have S0:s₀<1:=by dsimp [s₀];linarith only [S]
  have A0:r₀<r:=by dsimp [r₀];linarith only [R]
  have B0:s<s₀:=by dsimp [s₀];linarith only [S]
  have K0:∀t∉Icc r s,η t=0:=fun t X=>notMem_support.mp (fun Y=>X (Ioo_subset_Icc_self (T (subset_closure Y))))
  have L:=actual_height_radial_moment_test H U E R0 (A0.trans (RS.trans B0)) S0 A0 B0 K0 q β
  have C:(∫t in Ioo (0:ℝ) 1,f t*deriv η t+g t*η t)=(∫t in r..s,f t*deriv η t+g t*η t):=
    compact_supported_scalar_full_chart_eq_interval R RS S (fun t X=>by
      obtain ⟨E0,E1⟩:=compact_test_derivative_outside_tsupport T X
      rw [E0,E1,mul_zero,mul_zero,add_zero])
  have E0:Continuous (deriv η):=(E.deriv' (n:=1)).continuous
  rw [←intervalIntegral.integral_add (FI.mul_continuousOn E0.continuousOn) (GI.mul_continuousOn E.continuous.continuousOn),←C]
  exact L

theorem actual_state_force_local_weak_flux {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀)
    (P : CirclePeriodicGraph h₀) (F : DiskGradientL2) (q : ℕ) (β : ℝ)
    {r s : ℝ} (R : 0<r) (RS : r<s) (S : s<1):
    let u:=periodicHeightForce H P F
    let z:=periodicHeightOperator H P u
    ScalarWeakDerivativeOn r s
      (fun t=>radialWeight t*weakPointwiseCosMoment (weakUnweightedR u.1) q β t)
      (fun t=>(q:ℝ)^2*angularWeight t*weakPointwiseCosMoment z q β t-weakPointwiseCosMoment F q β t) := by
  dsimp only
  let u:=periodicHeightForce H P F
  let z:=periodicHeightOperator H P u
  let f:=weakPointwiseCosMoment z q β
  let g:=weakPointwiseCosMoment (weakUnweightedR u.1) q β
  let J:=weakPointwiseCosMoment F q β
  have FI:IntervalIntegrable f volume r s:=compact_cos_moment_interval_integrable RS.le
    ((Lp.memLp z).mono_measure (compact_green_measure_le R S)) q β
  have GI:IntervalIntegrable g volume r s:=compact_cos_moment_interval_integrable RS.le
    (weak_unweighted_radial_local_memLp u.1 R RS S) q β
  have JI:IntervalIntegrable J volume r s:=compact_cos_moment_interval_integrable RS.le
    ((Lp.memLp F).mono_measure (compact_green_measure_le R S)) q β
  have Z:∀t∈uIcc r s,t∈Ioo (0:ℝ) 1:=by
    rw [uIcc_of_le RS.le]
    exact fun t T=>⟨R.trans_le T.1,T.2.trans_lt S⟩
  have PC:ContinuousOn radialWeight (uIcc r s):=fun t T=>(jacobi_radial_weight_d (Z t T)).continuousAt.continuousWithinAt
  have WC:ContinuousOn angularWeight (uIcc r s):=fun t T=>(jacobi_angular_weight_d (Z t T)).continuousAt.continuousWithinAt
  have RG:IntervalIntegrable (fun t=>radialWeight t*g t) volume r s:=GI.continuousOn_mul PC
  have AF:IntervalIntegrable (fun t=>angularWeight t*f t) volume r s:=FI.continuousOn_mul WC
  refine ⟨RG,by simpa only [mul_assoc] using (AF.const_mul ((q:ℝ)^2)).sub JI,?_⟩
  intro η E K T
  have K0:∀t∉Icc r s,η t=0:=fun t X=>notMem_support.mp (fun Y=>X (Ioo_subset_Icc_self (T (subset_closure Y))))
  have L:=actual_state_height_force_modal_weak_ode H P F E R S K0 q β
  have X0:=compact_supported_scalar_full_chart_eq_interval R RS S (f:=fun t=>radialWeight t*g t*deriv η t)
    (fun t X=>by rw [(compact_test_derivative_outside_tsupport T X).2,mul_zero])
  have X1:=compact_supported_scalar_full_chart_eq_interval R RS S (f:=fun t=>angularWeight t*f t*η t)
    (fun t X=>by rw [(compact_test_derivative_outside_tsupport T X).1,mul_zero])
  have X2:=compact_supported_scalar_full_chart_eq_interval R RS S (f:=fun t=>J t*η t)
    (fun t X=>by rw [(compact_test_derivative_outside_tsupport T X).1,mul_zero])
  change (∫t in Ioo (0:ℝ) 1,radialWeight t*g t*deriv η t)+
    (q:ℝ)^2*(∫t in Ioo (0:ℝ) 1,angularWeight t*f t*η t)=∫t in Ioo (0:ℝ) 1,J t*η t at L
  rw [X0,X1,X2] at L
  have E0:Continuous (deriv η):=(E.deriv' (n:=1)).continuous
  have D0:ContinuousOn η (uIcc r s):=E.continuous.continuousOn
  have EE:(fun t=>(q:ℝ)^2*angularWeight t*f t*η t)=fun t=>(q:ℝ)^2*(angularWeight t*f t*η t):=by funext t;ring
  change (∫t in r..s,radialWeight t*g t*deriv η t)+(∫t in r..s,((q:ℝ)^2*angularWeight t*f t-J t)*η t)=0
  simp_rw [sub_mul]
  have AI:IntervalIntegrable (fun t=>(q:ℝ)^2*angularWeight t*f t*η t) volume r s:=by
    simpa only [mul_assoc] using ((AF.const_mul ((q:ℝ)^2)).mul_continuousOn D0)
  rw [intervalIntegral.integral_sub AI (JI.mul_continuousOn D0),
    EE,intervalIntegral.integral_const_mul]
  linarith only [L]

#print axioms actual_state_force_local_weak_flux
end AdS4CFT3.DiskQES.Angular
