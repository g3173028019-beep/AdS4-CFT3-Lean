import AdS4CFT3.DiskQESCovariantRadialJacobiCoefficientC1

/-! # Strong C² actual coupled Jacobi modes under continuous state moments

The true original physical flux Euler equation has
continuous right-hand sides whenever the supplied
measured source moments have continuous representatives.
Hence the actual global radial fluxes are C¹. The
constructed background's kinetic coefficients and its
exact nondegenerate mixed inverse are C¹. The original
normalized inverse equations then show both radial
height derivatives are C¹, so the actual global
physical height modes are genuinely ContDiffOn ℝ 2
on the true open interior. This is a conditional
state-regularity result, not arbitrary L² C².
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem global_measured_C1_mode_contDiffOn {f g v:ℝ→ℝ} (V:GlobalMeasuredC1Mode f g v):
    ContDiffOn ℝ 1 v (Ioo (0:ℝ) 1):=
  actual_C1_of_continuous_derivative (fun t T=>(V.C1 t T).1.hasDerivAt)
    (fun t T=>(V.C1 t T).2.continuousWithinAt)

theorem SmallActualCovariantRadialSolution.classical_mode_strong_C2 {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (F J:DiskGradientL2)
    (E:∀z,S.physicalJacobiPair u z+S.stateJacobiWork F J z=0) (q:ℕ) (β:ℝ) {v w f g:ℝ→ℝ}
    (V:GlobalMeasuredC1Mode (S.jacobiHeightMoment u 0 q β) (S.jacobiHeightRadialMoment u 0 q β) v)
    (W:GlobalMeasuredC1Mode (S.jacobiHeightMoment u 1 q β) (S.jacobiHeightRadialMoment u 1 q β) w)
    (FC:ContinuousOn f (Ioo (0:ℝ) 1)) (GC:ContinuousOn g (Ioo (0:ℝ) 1))
    (FA:weakPointwiseCosMoment F q β=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] f)
    (GA:weakPointwiseCosMoment J q β=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] g):
    ContDiffOn ℝ 2 v (Ioo (0:ℝ) 1) ∧ ContDiffOn ℝ 2 w (Ioo (0:ℝ) 1) ∧
      (∀t∈Ioo (0:ℝ) 1,HasDerivAt (S.classicalModeSpatialFlux v w)
        (S.classicalModeSpatialForce q v w t+f t) t ∧
        HasDerivAt (S.classicalModeTemporalFlux v w) (S.classicalModeTemporalForce q v w t+g t) t) := by
  have V1:=global_measured_C1_mode_contDiffOn V
  have W1:=global_measured_C1_mode_contDiffOn W
  have L:∀t∈Ioo (0:ℝ) 1,HasDerivAt (S.classicalModeSpatialFlux v w)
      (S.classicalModeSpatialForce q v w t+f t) t ∧
      HasDerivAt (S.classicalModeTemporalFlux v w) (S.classicalModeTemporalForce q v w t+g t) t:=
    fun _ T=>S.classical_mode_strong_flux u F J E q β V W FC GC FA GA T
  obtain ⟨A,B⟩:=S.classical_mode_forces_continuous q V.C1 W.C1
  have P:ContDiffOn ℝ 1 (S.classicalModeSpatialFlux v w) (Ioo (0:ℝ) 1):=
    actual_C1_of_continuous_derivative (fun t T=>(L t T).1) (A.add FC)
  have Q:ContDiffOn ℝ 1 (S.classicalModeTemporalFlux v w) (Ioo (0:ℝ) 1):=
    actual_C1_of_continuous_derivative (fun t T=>(L t T).2) (B.add GC)
  have R (i:Fin 2):ContDiffOn ℝ 1 (S.normalizedClassicalFluxRHS i v w) (Ioo (0:ℝ) 1):=
    S.normalized_classical_rhs_C1 V1 P Q i
  have C (i j:Fin 5):ContDiffOn ℝ 1 (S.normalizedKineticInverseCoefficient i j) (Ioo (0:ℝ) 1):=
    S.normalized_kinetic_inverse_coefficient_C1 i j
  have DV:ContDiffOn ℝ 1 (deriv v) (Ioo (0:ℝ) 1):=
    (((C 3 3).mul (R 0)).sub ((C 1 3).mul (R 1))).congr
      (fun t T=>(S.classical_flux_normalized_inverse_exact v w T).1)
  have DW:ContDiffOn ℝ 1 (deriv w) (Ioo (0:ℝ) 1):=
    (((C 1 1).mul (R 1)).sub ((C 1 3).mul (R 0))).congr
      (fun t T=>(S.classical_flux_normalized_inverse_exact v w T).2)
  refine ⟨?_,?_,L⟩
  · rw [show (2:ℕ∞ω)=1+1 by decide,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun t T=>(V.C1 t T).1.differentiableWithinAt,fun H=>False.elim ((by decide : (1:ℕ∞ω)≠ω) H),DV⟩
  · rw [show (2:ℕ∞ω)=1+1 by decide,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun t T=>(W.C1 t T).1.differentiableWithinAt,fun H=>False.elim ((by decide : (1:ℕ∞ω)≠ω) H),DW⟩

theorem SmallActualCovariantRadialSolution.actual_state_jacobi_mode_strong_C2 {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (F J:DiskGradientL2) (q:ℕ) (β:ℝ) {f g:ℝ→ℝ}
    (FC:ContinuousOn f (Ioo (0:ℝ) 1)) (GC:ContinuousOn g (Ioo (0:ℝ) 1))
    (FA:weakPointwiseCosMoment F q β=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] f)
    (GA:weakPointwiseCosMoment J q β=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] g):
    let u:=S.stateJacobiResponse F J
    ∃v w:ℝ→ℝ,
      GlobalMeasuredC1Mode (S.jacobiHeightMoment u 0 q β) (S.jacobiHeightRadialMoment u 0 q β) v ∧
      GlobalMeasuredC1Mode (S.jacobiHeightMoment u 1 q β) (S.jacobiHeightRadialMoment u 1 q β) w ∧
      ContDiffOn ℝ 2 v (Ioo (0:ℝ) 1) ∧ ContDiffOn ℝ 2 w (Ioo (0:ℝ) 1) ∧
      (∀t∈Ioo (0:ℝ) 1,HasDerivAt (S.classicalModeSpatialFlux v w)
        (S.classicalModeSpatialForce q v w t+f t) t ∧
        HasDerivAt (S.classicalModeTemporalFlux v w) (S.classicalModeTemporalForce q v w t+g t) t):=by
  dsimp only
  let u:=S.stateJacobiResponse F J
  have E:∀z,S.physicalJacobiPair u z+S.stateJacobiWork F J z=0:=by
    intro z
    change S.physicalJacobiPair (S.stateJacobiResponse F J) z+S.stateJacobiWork F J z=0
    rw [S.state_jacobi_physical_work,neg_add_cancel]
  obtain ⟨v,V⟩:=S.global_actual_normal_jacobi_height_mode u F J E 0 q β
  obtain ⟨w,W⟩:=S.global_actual_normal_jacobi_height_mode u F J E 1 q β
  exact ⟨v,w,V,W,S.classical_mode_strong_C2 u F J E q β V W FC GC FA GA⟩

#print axioms SmallActualCovariantRadialSolution.actual_state_jacobi_mode_strong_C2
end AdS4CFT3.DiskQES.Covariant
