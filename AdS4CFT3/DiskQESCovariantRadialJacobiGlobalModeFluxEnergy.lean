import AdS4CFT3.DiskQESCovariantRadialJacobiGlobalModeFlux

/-! # Full weighted flux energy and zero-mode driving integrability

The true normalized Jacobi coefficients are globally
bounded on the physical disk. Combining them with the
actual measured Fourier moments gives full radial L²
control of each normalized cosine-column response.
Consequently the two physical radial fluxes have finite
inverse-radial-weight energy. At zero angular frequency
the angular force disappears; the remaining spatial
height force and both actual affine source moments
are globally L². These are the precise inputs needed
to analyze the true zero-mode axis without imposing
an artificial Dirichlet tip value.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

def SmallActualCovariantRadialSolution.modeBasisCosMoment {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (q:ℕ) (β:ℝ) (j:Fin 5) (t:ℝ):ℝ :=
  radialScaledHessianPair t (S.height t) (radialClosedHeightExtension S.spaceSlope t)
    (radialClosedHeightExtension S.timeSlope t) (S.weakJacobiCosMoments u q β t) (scaledNormalBasis j)

theorem SmallActualCovariantRadialSolution.mode_basis_cos_moment_memLp {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (q:ℕ) (β:ℝ) (j:Fin 5):
    MemLp (S.modeBasisCosMoment u q β j) 2 (volume.restrict (Ioo (0:ℝ) 1)):=by
  let m:=S.weakJacobiCosMoments u q β
  let c:=fun i:Fin 5=>S.modeJacobiCoefficient i j
  have I (i:Fin 5):MemLp (fun t=>m t i) 2 (volume.restrict (Ioo (0:ℝ) 1)):=
    actual_cos_moment_memLp (Lp.memLp (S.jacobiComponent i u)) q β
  have P (i:Fin 5):MemLp (fun t=>m t i*c i t) 2 (volume.restrict (Ioo (0:ℝ) 1)):=by
    have C:Continuous (c i):=S.mode_jacobi_coefficient_continuous i j
    apply (I i).of_le_mul ((I i).aestronglyMeasurable.mul C.measurable.aestronglyMeasurable)
    exact ae_of_all _ fun t=>by
      change ‖m t i*c i t‖≤‖S.closedScaledHessianPair (scaledNormalBasis i) (scaledNormalBasis j)‖*‖m t i‖
      rw [norm_mul,mul_comm ‖m t i‖]
      exact mul_le_mul_of_nonneg_right (S.actual_jacobi_coefficient_bound i j (t,0)) (norm_nonneg _)
  have H:MemLp (fun t=>∑i:Fin 5,m t i*c i t) 2 (volume.restrict (Ioo (0:ℝ) 1)):=
    memLp_finsetSum Finset.univ (fun i _=>P i)
  apply (memLp_congr_ae ?_).mp H
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
  change (∑i:Fin 5,m t i*c i t)=S.modeBasisCosMoment u q β j t
  unfold SmallActualCovariantRadialSolution.modeBasisCosMoment
  rw [radial_scaled_hessian_left_expand]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  exact S.mode_jacobi_coefficient_exact i j T

theorem SmallActualCovariantRadialSolution.jacobi_physical_mode_flux_inverse_weight_energy {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (q:ℕ) (β:ℝ):
    IntegrableOn (fun t=>(S.jacobiSpatialModeFlux u q β t)^2/radialWeight t) (Ioo (0:ℝ) 1) volume ∧
    IntegrableOn (fun t=>(S.jacobiTemporalModeFlux u q β t)^2/radialWeight t) (Ioo (0:ℝ) 1) volume := by
  have A:∀j:Fin 5,IntegrableOn (fun t=>(S.modeBasisCosMoment u q β j t)^2) (Ioo (0:ℝ) 1) volume:=
    fun j=>(S.mode_basis_cos_moment_memLp u q β j).integrable_sq
  constructor
  · apply (A 1).congr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
    have P:0<radialWeight t:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
    unfold SmallActualCovariantRadialSolution.jacobiSpatialModeFlux scaledJacobiSpatialModeFlux
    change (S.modeBasisCosMoment u q β 1 t)^2=(sqrt (radialWeight t)*S.modeBasisCosMoment u q β 1 t)^2/radialWeight t
    rw [mul_pow,sq_sqrt P.le]
    field_simp [P.ne']
  · apply (A 3).congr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
    have P:0<radialWeight t:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
    unfold SmallActualCovariantRadialSolution.jacobiTemporalModeFlux scaledJacobiTemporalModeFlux
    change (S.modeBasisCosMoment u q β 3 t)^2=(sqrt (radialWeight t)*S.modeBasisCosMoment u q β 3 t)^2/radialWeight t
    rw [mul_pow,sq_sqrt P.le]
    field_simp [P.ne']

theorem SmallActualCovariantRadialSolution.classical_mode_flux_inverse_weight_energy {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (q:ℕ) (β:ℝ) {v w:ℝ→ℝ}
    (V:GlobalMeasuredC1Mode (S.jacobiHeightMoment u 0 q β) (S.jacobiHeightRadialMoment u 0 q β) v)
    (W:GlobalMeasuredC1Mode (S.jacobiHeightMoment u 1 q β) (S.jacobiHeightRadialMoment u 1 q β) w):
    IntegrableOn (fun t=>(S.classicalModeSpatialFlux v w t)^2/radialWeight t) (Ioo (0:ℝ) 1) volume ∧
    IntegrableOn (fun t=>(S.classicalModeTemporalFlux v w t)^2/radialWeight t) (Ioo (0:ℝ) 1) volume := by
  obtain ⟨P,Q⟩:=S.classical_mode_flux_ae u q β V W
  obtain ⟨I,J⟩:=S.jacobi_physical_mode_flux_inverse_weight_energy u q β
  constructor
  · apply I.congr
    filter_upwards [P] with t T
    rw [T]
  · apply J.congr
    filter_upwards [Q] with t T
    rw [T]

theorem SmallActualCovariantRadialSolution.zero_mode_spatial_force_memLp {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (β:ℝ):
    MemLp (S.jacobiSpatialModeForce u 0 β) 2 (volume.restrict (Ioo (0:ℝ) 1)):=by
  have E:S.jacobiSpatialModeForce u 0 β=S.modeBasisCosMoment u 0 β 0:=by
    funext t
    unfold SmallActualCovariantRadialSolution.jacobiSpatialModeForce scaledJacobiSpatialModeForce
      SmallActualCovariantRadialSolution.modeBasisCosMoment
    simp
  rw [E]
  exact S.mode_basis_cos_moment_memLp u 0 β 0

theorem SmallActualCovariantRadialSolution.zero_mode_temporal_force_zero {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (β:ℝ):
    S.jacobiTemporalModeForce u 0 β=0:=by
  funext t
  unfold SmallActualCovariantRadialSolution.jacobiTemporalModeForce scaledJacobiTemporalModeForce
  simp

theorem SmallActualCovariantRadialSolution.zero_mode_rhs_memLp {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (F J:DiskGradientL2) (β:ℝ):
    MemLp (fun t=>S.jacobiSpatialModeForce u 0 β t+weakPointwiseCosMoment F 0 β t) 2
      (volume.restrict (Ioo (0:ℝ) 1)) ∧
    MemLp (fun t=>S.jacobiTemporalModeForce u 0 β t+weakPointwiseCosMoment J 0 β t) 2
      (volume.restrict (Ioo (0:ℝ) 1)):=by
  constructor
  · exact (S.zero_mode_spatial_force_memLp u β).add (actual_cos_moment_memLp (Lp.memLp F) 0 β)
  · rw [S.zero_mode_temporal_force_zero]
    simpa only [Pi.zero_apply,zero_add] using actual_cos_moment_memLp (Lp.memLp J) 0 β

#print axioms SmallActualCovariantRadialSolution.classical_mode_flux_inverse_weight_energy
#print axioms SmallActualCovariantRadialSolution.zero_mode_rhs_memLp
end AdS4CFT3.DiskQES.Covariant
