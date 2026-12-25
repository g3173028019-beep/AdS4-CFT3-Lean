import AdS4CFT3.DiskQESCovariantRadialJacobiNormalizedKineticInverse

/-! # True finite zero-frequency axis heights of both coupled normals

The derived zero axis flux gives its genuine L² tail,
which remains L¹ after division by the physical
degenerate radial weight. The exact height-to-flux
quotients and normalized mixed inverse matrix are
bounded. The reconstructed spatial height is already
globally L², hence L¹. Consequently both actual zero-mode
classical height derivatives are L¹ and their finite axis
height limits exist. No artificial zero-frequency
Dirichlet condition is imposed on either normal.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem SmallActualCovariantRadialSolution.zero_mode_normalized_rhs_integrable {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (F J:DiskGradientL2)
    (E:∀z,S.physicalJacobiPair u z+S.stateJacobiWork F J z=0) (β:ℝ) {v w:ℝ→ℝ}
    (V:GlobalMeasuredC1Mode (S.jacobiHeightMoment u 0 0 β) (S.jacobiHeightRadialMoment u 0 0 β) v)
    (W:GlobalMeasuredC1Mode (S.jacobiHeightMoment u 1 0 β) (S.jacobiHeightRadialMoment u 1 0 β) w):
    IntegrableOn (S.normalizedClassicalFluxRHS 0 v w) (Ioo (0:ℝ) 1) volume ∧
    IntegrableOn (S.normalizedClassicalFluxRHS 1 v w) (Ioo (0:ℝ) 1) volume:=by
  letI:IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) 1)):=by infer_instance
  obtain ⟨_,_,P,Q⟩:=S.zero_mode_axis_flux_tails u F J E β V W
  obtain ⟨PC,QC⟩:=S.classical_mode_flux_continuous V.C1 W.C1
  have GI:MemLp (fun t=>S.jacobiSpatialModeForce u 0 β t+weakPointwiseCosMoment F 0 β t) 2
      (volume.restrict (Ioo (0:ℝ) 1)):=(S.zero_mode_rhs_memLp u F J β).1
  have JI:=actual_cos_moment_memLp (Lp.memLp J) 0 β
  have IP:=actual_tail_over_radial_weight_integrable GI PC P
  have IQ:=actual_tail_over_radial_weight_integrable JI QC Q
  have HV:MemLp v 2 (volume.restrict (Ioo (0:ℝ) 1)):=
    (memLp_congr_ae V.measured).2 (actual_cos_moment_memLp (Lp.memLp (S.normalHeightPair u 0)) 0 β)
  have H:IntegrableOn v (Ioo (0:ℝ) 1) volume:=HV.integrable (by norm_num)
  have R:Measurable (fun t=>sqrt (radialWeight t)):=
    continuous_sqrt.measurable.comp (by unfold radialWeight ang;fun_prop)
  have B1:∀t∈Ioo (0:ℝ) 1,‖S.modeJacobiCoefficient 0 1 t/sqrt (radialWeight t)‖≤‖S.closedHeightCouplingOne‖:=
    fun t T=>by simpa only [Real.norm_eq_abs] using (S.actual_height_coupling_uniform_bound T).1
  have B3:∀t∈Ioo (0:ℝ) 1,‖S.modeJacobiCoefficient 0 3 t/sqrt (radialWeight t)‖≤‖S.closedHeightCouplingThree‖:=
    fun t T=>by simpa only [Real.norm_eq_abs] using (S.actual_height_coupling_uniform_bound T).2
  have A1:=physical_bounded_mul_integrable H ((S.mode_jacobi_coefficient_continuous 0 1).measurable.div R) B1
  have A3:=physical_bounded_mul_integrable H ((S.mode_jacobi_coefficient_continuous 0 3).measurable.div R) B3
  exact ⟨IP.sub A1,IQ.sub A3⟩

theorem SmallActualCovariantRadialSolution.zero_mode_global_height_derivatives_integrable {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (F J:DiskGradientL2)
    (E:∀z,S.physicalJacobiPair u z+S.stateJacobiWork F J z=0) (β:ℝ) {v w:ℝ→ℝ}
    (V:GlobalMeasuredC1Mode (S.jacobiHeightMoment u 0 0 β) (S.jacobiHeightRadialMoment u 0 0 β) v)
    (W:GlobalMeasuredC1Mode (S.jacobiHeightMoment u 1 0 β) (S.jacobiHeightRadialMoment u 1 0 β) w):
    IntegrableOn (deriv v) (Ioo (0:ℝ) 1) volume ∧ IntegrableOn (deriv w) (Ioo (0:ℝ) 1) volume:=by
  obtain ⟨P,Q⟩:=S.zero_mode_normalized_rhs_integrable u F J E β V W
  have L (I:Fin 2) (i j:Fin 5) (K:IntegrableOn (S.normalizedClassicalFluxRHS I v w) (Ioo (0:ℝ) 1) volume):
      IntegrableOn (fun t=>S.normalizedKineticInverseCoefficient i j t*S.normalizedClassicalFluxRHS I v w t)
        (Ioo (0:ℝ) 1) volume:=
    physical_bounded_mul_integrable K (S.normalized_kinetic_inverse_coefficient_measurable i j)
      (fun _ T=>S.normalized_kinetic_inverse_coefficient_bound i j T)
  constructor
  · apply ((L 0 3 3 P).sub (L 1 1 3 Q)).congr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
    exact (S.classical_flux_normalized_inverse_exact v w T).1.symm
  · apply ((L 1 1 1 Q).sub (L 0 1 3 P)).congr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
    exact (S.classical_flux_normalized_inverse_exact v w T).2.symm

theorem SmallActualCovariantRadialSolution.zero_mode_global_finite_axis_height {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (F J:DiskGradientL2)
    (E:∀z,S.physicalJacobiPair u z+S.stateJacobiWork F J z=0) (β:ℝ) {v w:ℝ→ℝ}
    (V:GlobalMeasuredC1Mode (S.jacobiHeightMoment u 0 0 β) (S.jacobiHeightRadialMoment u 0 0 β) v)
    (W:GlobalMeasuredC1Mode (S.jacobiHeightMoment u 1 0 β) (S.jacobiHeightRadialMoment u 1 0 β) w):
    ∃ℓ₁ ℓ₂:ℝ,Tendsto v (𝓝[<] (1:ℝ)) (𝓝 ℓ₁) ∧ Tendsto w (𝓝[<] (1:ℝ)) (𝓝 ℓ₂):=by
  obtain ⟨R,T⟩:=S.zero_mode_global_height_derivatives_integrable u F J E β V W
  obtain ⟨ℓ₁,L₁⟩:=actual_integrable_derivative_axis_limit (fun t X=>(V.C1 t X).1.hasDerivAt)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr R)
  obtain ⟨ℓ₂,L₂⟩:=actual_integrable_derivative_axis_limit (fun t X=>(W.C1 t X).1.hasDerivAt)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr T)
  exact ⟨ℓ₁,ℓ₂,L₁,L₂⟩

theorem SmallActualCovariantRadialSolution.actual_state_jacobi_zero_mode_finite_axis_height {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (F J:DiskGradientL2) (β:ℝ):
    let u:=S.stateJacobiResponse F J
    ∃v w:ℝ→ℝ,∃ℓ₁ ℓ₂:ℝ,
      GlobalMeasuredC1Mode (S.jacobiHeightMoment u 0 0 β) (S.jacobiHeightRadialMoment u 0 0 β) v ∧
      GlobalMeasuredC1Mode (S.jacobiHeightMoment u 1 0 β) (S.jacobiHeightRadialMoment u 1 0 β) w ∧
      Tendsto v (𝓝[<] (1:ℝ)) (𝓝 ℓ₁) ∧ Tendsto w (𝓝[<] (1:ℝ)) (𝓝 ℓ₂) ∧
      Tendsto (S.classicalModeSpatialFlux v w) (𝓝[<] (1:ℝ)) (𝓝 0) ∧
      Tendsto (S.classicalModeTemporalFlux v w) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  dsimp only
  let u:=S.stateJacobiResponse F J
  have E:∀z,S.physicalJacobiPair u z+S.stateJacobiWork F J z=0:=by
    intro z
    change S.physicalJacobiPair (S.stateJacobiResponse F J) z+S.stateJacobiWork F J z=0
    rw [S.state_jacobi_physical_work,neg_add_cancel]
  obtain ⟨v,w,V,W,P,Q,_,_⟩:=S.actual_state_jacobi_zero_mode_axis_flux F J β
  obtain ⟨ℓ₁,ℓ₂,L₁,L₂⟩:=S.zero_mode_global_finite_axis_height u F J E β V W
  exact ⟨v,w,ℓ₁,ℓ₂,V,W,L₁,L₂,P,Q⟩

#print axioms SmallActualCovariantRadialSolution.actual_state_jacobi_zero_mode_finite_axis_height
end AdS4CFT3.DiskQES.Covariant
