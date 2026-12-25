import AdS4CFT3.DiskQESCovariantRadialJacobiModeHeightCompatibility

/-! # Genuine local integrability of measured coupled mode fluxes

All projected components are actual L² moments of the
completed physical weak solution. Each true normalized
Jacobi matrix entry has the previously verified continuous
closed-chart extension; physical weight square roots are
continuous on compact interior strips. Therefore both
mode fluxes and lower-order forces are honest locally
integrable functions, as are the measured state forces.
No additional pointwise regularity of the weak solution
is assumed.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem SmallActualCovariantRadialSolution.jacobi_cos_moment_locally_integrable {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (q:ℕ) (β:ℝ) (i:Fin 5)
    {r s:ℝ} (R:0<r) (RS:r<s) (T:s<1):
    IntervalIntegrable (fun t=>S.weakJacobiCosMoments u q β t i) volume r s :=
  compact_cos_moment_interval_integrable RS.le
    ((Lp.memLp (S.jacobiComponent i u)).mono_measure (compact_green_measure_le R T)) q β

theorem SmallActualCovariantRadialSolution.jacobi_sin_moment_locally_integrable {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (q:ℕ) (β:ℝ) (i:Fin 5)
    {r s:ℝ} (R:0<r) (RS:r<s) (T:s<1):
    IntervalIntegrable (fun t=>S.weakJacobiSinMoments u q β t i) volume r s := by
  change IntervalIntegrable (weakPointwiseSinMoment (S.jacobiComponent i u) q β) volume r s
  rw [actual_global_sin_moment_eq_cos]
  exact S.jacobi_cos_moment_locally_integrable u q (β-π/2) i R RS T

theorem SmallActualCovariantRadialSolution.jacobi_moment_basis_locally_integrable {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (m:ℝ→ScaledNormalJet) (j:Fin 5)
    {r s:ℝ} (R:0<r) (RS:r<s) (T:s<1)
    (I:∀i:Fin 5,IntervalIntegrable (fun t=>m t i) volume r s):
    IntervalIntegrable (fun t=>radialScaledHessianPair t (S.height t) (radialClosedHeightExtension S.spaceSlope t)
      (radialClosedHeightExtension S.timeSlope t) (m t) (scaledNormalBasis j)) volume r s := by
  let c:=fun i:Fin 5=>radialClosedHeightExtension (S.closedScaledHessianPair (scaledNormalBasis i) (scaledNormalBasis j))
  have C (i:Fin 5):Continuous (c i):=radial_closed_height_extension_continuous _
  have P (i:Fin 5):IntervalIntegrable (fun t=>m t i*c i t) volume r s:=
    (I i).mul_continuousOn (C i).continuousOn
  have Q:IntervalIntegrable (fun t=>∑i:Fin 5,m t i*c i t) volume r s:=by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le RS.le).2
    exact integrable_finsetSum _ (fun i _=>(intervalIntegrable_iff_integrableOn_Ioo_of_le RS.le).1 (P i))
  apply Q.congr_uIoo
  intro t T0
  rw [uIoo_of_le RS.le] at T0
  have X:t∈Ioo (0:ℝ) 1:=⟨R.trans T0.1,T0.2.trans T⟩
  change (∑i:Fin 5,m t i*c i t)=radialScaledHessianPair t (S.height t)
    (radialClosedHeightExtension S.spaceSlope t) (radialClosedHeightExtension S.timeSlope t) (m t) (scaledNormalBasis j)
  rw [radial_scaled_hessian_left_expand]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  exact S.actual_jacobi_coefficient_exact i j (x:=(t,0)) X

theorem SmallActualCovariantRadialSolution.jacobi_mode_flux_force_locally_integrable {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (q:ℕ) (β:ℝ)
    {r s:ℝ} (R:0<r) (RS:r<s) (T:s<1):
    IntervalIntegrable (S.jacobiSpatialModeFlux u q β) volume r s ∧
    IntervalIntegrable (S.jacobiTemporalModeFlux u q β) volume r s ∧
    IntervalIntegrable (S.jacobiSpatialModeForce u q β) volume r s ∧
    IntervalIntegrable (S.jacobiTemporalModeForce u q β) volume r s := by
  have Z:∀t∈uIcc r s,t∈Ioo (0:ℝ) 1:=by
    rw [uIcc_of_le RS.le]
    exact fun t X=>⟨R.trans_le X.1,X.2.trans_lt T⟩
  have P:ContinuousOn (fun t=>sqrt (radialWeight t)) (uIcc r s):=
    (show ContinuousOn radialWeight (uIcc r s) from fun t X=>
      (jacobi_radial_weight_d (Z t X)).continuousAt.continuousWithinAt).sqrt
  have A:ContinuousOn (fun t=>sqrt (angularWeight t)) (uIcc r s):=
    (show ContinuousOn angularWeight (uIcc r s) from fun t X=>
      (jacobi_angular_weight_d (Z t X)).continuousAt.continuousWithinAt).sqrt
  have C (j:Fin 5):IntervalIntegrable (fun t=>radialScaledHessianPair t (S.height t)
      (radialClosedHeightExtension S.spaceSlope t) (radialClosedHeightExtension S.timeSlope t)
      (S.weakJacobiCosMoments u q β t) (scaledNormalBasis j)) volume r s:=
    S.jacobi_moment_basis_locally_integrable (S.weakJacobiCosMoments u q β) j R RS T
      (fun i=>S.jacobi_cos_moment_locally_integrable u q β i R RS T)
  have D (j:Fin 5):IntervalIntegrable (fun t=>radialScaledHessianPair t (S.height t)
      (radialClosedHeightExtension S.spaceSlope t) (radialClosedHeightExtension S.timeSlope t)
      (S.weakJacobiSinMoments u q β t) (scaledNormalBasis j)) volume r s:=
    S.jacobi_moment_basis_locally_integrable (S.weakJacobiSinMoments u q β) j R RS T
      (fun i=>S.jacobi_sin_moment_locally_integrable u q β i R RS T)
  have A0:ContinuousOn (fun t=>(q:ℝ)*sqrt (angularWeight t)) (uIcc r s):=continuousOn_const.mul A
  have A1:ContinuousOn (fun t=>-(q:ℝ)*sqrt (angularWeight t)) (uIcc r s):=continuousOn_const.mul A
  exact ⟨(C 1).continuousOn_mul P,(C 3).continuousOn_mul P,
    (C 0).sub ((D 2).continuousOn_mul A0),(D 4).continuousOn_mul A1⟩

#print axioms SmallActualCovariantRadialSolution.jacobi_mode_flux_force_locally_integrable
end AdS4CFT3.DiskQES.Covariant
