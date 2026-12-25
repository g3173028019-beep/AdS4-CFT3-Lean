import AdS4CFT3.DiskQESCovariantRadialJacobiModeLocalIntegrability

/-! # True local weak flux equations and absolutely continuous radial readout

Transfer the exact full chart moment equations to each
compact interior strip using only actual support.
Both physical radial normal fluxes are genuine scalar
weak derivatives with the precise measured state residual
as their derivative. The proven scalar primitive theorem
then supplies actual locally absolutely continuous flux
representatives. This is valid even for arbitrary L² state
sources, without incorrectly promoting those sources to
continuous functions.
-/
noncomputable section
open Real Set Filter MeasureTheory Function
open scoped Topology Interval ContDiff
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem scalar_local_weak_flux_of_full_chart {r s:ℝ} (R:0<r) (RS:r<s) (T:s<1)
    {f g j:ℝ→ℝ} (IF:IntervalIntegrable f volume r s) (IG:IntervalIntegrable g volume r s)
    (IJ:IntervalIntegrable j volume r s)
    (E:∀η:ℝ→ℝ,ContDiff ℝ 2 η→(∀t∉Icc r s,η t=0)→
      (∫t in Ioo (0:ℝ) 1,f t*deriv η t+g t*η t)+(∫t in Ioo (0:ℝ) 1,η t*j t)=0):
    ScalarWeakDerivativeOn r s f (fun t=>g t+j t):=by
  refine ⟨IF,IG.add IJ,?_⟩
  intro η C K H
  have Z:∀t∉Icc r s,η t=0:=fun t X=>notMem_support.mp (fun Y=>X (Ioo_subset_Icc_self (H (subset_closure Y))))
  have L:=E η C Z
  have X0:=compact_supported_scalar_full_chart_eq_interval R RS T (f:=fun t=>f t*deriv η t+g t*η t)
    (fun t X=>by
      obtain ⟨A,B⟩:=compact_test_derivative_outside_tsupport H X
      rw [A,B,mul_zero,mul_zero,add_zero])
  have X1:=compact_supported_scalar_full_chart_eq_interval R RS T (f:=fun t=>η t*j t)
    (fun t X=>by rw [(compact_test_derivative_outside_tsupport H X).1,zero_mul])
  rw [X0,X1] at L
  have D:ContinuousOn (deriv η) (uIcc r s):=(C.deriv' (n:=1)).continuous.continuousOn
  have A:ContinuousOn η (uIcc r s):=C.continuous.continuousOn
  rw [intervalIntegral.integral_add (IF.mul_continuousOn D) (IG.mul_continuousOn A)] at L
  have J:(∫t in r..s,η t*j t)=(∫t in r..s,j t*η t):=intervalIntegral.integral_congr
    (fun t _=>mul_comm _ _)
  rw [J] at L
  change (∫t in r..s,f t*deriv η t)+(∫t in r..s,(g t+j t)*η t)=0
  simp_rw [add_mul]
  rw [intervalIntegral.integral_add (IG.mul_continuousOn A) (IJ.mul_continuousOn A)]
  linarith only [L]

theorem SmallActualCovariantRadialSolution.jacobi_spatial_mode_local_weak_flux {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (F J:DiskGradientL2)
    (E:∀v,S.physicalJacobiPair u v+S.stateJacobiWork F J v=0)
    (q:ℕ) (β:ℝ) {r s:ℝ} (R:0<r) (RS:r<s) (T:s<1):
    ScalarWeakDerivativeOn r s (S.jacobiSpatialModeFlux u q β)
      (fun t=>S.jacobiSpatialModeForce u q β t+weakPointwiseCosMoment F q β t):=by
  obtain ⟨IF,_,IG,_⟩:=S.jacobi_mode_flux_force_locally_integrable u q β R RS T
  have IJ:=compact_cos_moment_interval_integrable RS.le
    ((Lp.memLp F).mono_measure (compact_green_measure_le R T)) q β
  apply scalar_local_weak_flux_of_full_chart R RS T IF IG IJ
  intro η C H
  exact S.weak_jacobi_spatial_mode_equation u F J E C R T H q β

theorem SmallActualCovariantRadialSolution.jacobi_temporal_mode_local_weak_flux {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (F J:DiskGradientL2)
    (E:∀v,S.physicalJacobiPair u v+S.stateJacobiWork F J v=0)
    (q:ℕ) (β:ℝ) {r s:ℝ} (R:0<r) (RS:r<s) (T:s<1):
    ScalarWeakDerivativeOn r s (S.jacobiTemporalModeFlux u q β)
      (fun t=>S.jacobiTemporalModeForce u q β t+weakPointwiseCosMoment J q β t):=by
  obtain ⟨_,IF,_,IG⟩:=S.jacobi_mode_flux_force_locally_integrable u q β R RS T
  have IJ:=compact_cos_moment_interval_integrable RS.le
    ((Lp.memLp J).mono_measure (compact_green_measure_le R T)) q β
  apply scalar_local_weak_flux_of_full_chart R RS T IF IG IJ
  intro η C H
  exact S.weak_jacobi_temporal_mode_equation u F J E C R T H q β

theorem SmallActualCovariantRadialSolution.jacobi_mode_local_flux_primitives {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (F J:DiskGradientL2)
    (E:∀v,S.physicalJacobiPair u v+S.stateJacobiWork F J v=0)
    (q:ℕ) (β:ℝ) {r s:ℝ} (R:0<r) (RS:r<s) (T:s<1):
    (∃c:ℝ,∀ᵐt ∂volume.restrict (Ioo r s),S.jacobiSpatialModeFlux u q β t=
      c+∫x in r..t,S.jacobiSpatialModeForce u q β x+weakPointwiseCosMoment F q β x) ∧
    (∃c:ℝ,∀ᵐt ∂volume.restrict (Ioo r s),S.jacobiTemporalModeFlux u q β t=
      c+∫x in r..t,S.jacobiTemporalModeForce u q β x+weakPointwiseCosMoment J q β x):=
  ⟨scalar_weak_primitive_absolutelyContinuousOn RS (S.jacobi_spatial_mode_local_weak_flux u F J E q β R RS T),
    scalar_weak_primitive_absolutelyContinuousOn RS (S.jacobi_temporal_mode_local_weak_flux u F J E q β R RS T)⟩

#print axioms SmallActualCovariantRadialSolution.jacobi_mode_local_flux_primitives
end AdS4CFT3.DiskQES.Covariant
