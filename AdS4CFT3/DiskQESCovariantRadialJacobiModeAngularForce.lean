import AdS4CFT3.DiskQESCovariantRadialJacobiZeroModeUVHeight

/-! # Literal angular force of the coupled physical mode heights

The true radial-background angular Hessian has its
spatial/time mixed minor but no radial-height cross entries.
The actual measured angular moment compatibility identifies
each sine weighted slope with the same actual cosine
height moment. Therefore the original lower-order radial
normal forces have an exact q² angular-weight height matrix
term, with the spatial normal retaining its real
additional height/radial coupling. This is required for
positive-frequency UV flux integrability.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem radial_jacobi_angular_column_two (t h p a:ℝ) (y:ScaledNormalJet):
    radialScaledHessianPair t h p a y (scaledNormalBasis 2)=
      y 2*radialScaledHessianPair t h p a (scaledNormalBasis 2) (scaledNormalBasis 2)+
      y 4*radialScaledHessianPair t h p a (scaledNormalBasis 4) (scaledNormalBasis 2):=by
  unfold radialScaledHessianPair radialScaledSecondPair radialScaledFirst scaledNormalBasis
  norm_num
  ring

theorem radial_jacobi_angular_column_four (t h p a:ℝ) (y:ScaledNormalJet):
    radialScaledHessianPair t h p a y (scaledNormalBasis 4)=
      y 2*radialScaledHessianPair t h p a (scaledNormalBasis 2) (scaledNormalBasis 4)+
      y 4*radialScaledHessianPair t h p a (scaledNormalBasis 4) (scaledNormalBasis 4):=by
  unfold radialScaledHessianPair radialScaledSecondPair radialScaledFirst scaledNormalBasis
  norm_num
  ring

def SmallActualCovariantRadialSolution.classicalModeAngularHeightForce {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (q:ℕ) (j:Fin 5) (v w:ℝ→ℝ) (t:ℝ):ℝ :=
  (q:ℝ)^2*angularWeight t*(S.modeJacobiCoefficient 2 j t*v t+S.modeJacobiCoefficient 4 j t*w t)

theorem SmallActualCovariantRadialSolution.actual_mode_angular_height_force_exact {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (q:ℕ) (β:ℝ) {v w:ℝ→ℝ}
    (V:GlobalMeasuredC1Mode (S.jacobiHeightMoment u 0 q β) (S.jacobiHeightRadialMoment u 0 q β) v)
    (W:GlobalMeasuredC1Mode (S.jacobiHeightMoment u 1 q β) (S.jacobiHeightRadialMoment u 1 q β) w):
    (S.jacobiSpatialModeForce u q β=ᵐ[volume.restrict (Ioo (0:ℝ) 1)]
      fun t=>S.modeBasisCosMoment u q β 0 t+S.classicalModeAngularHeightForce q 2 v w t) ∧
    (S.jacobiTemporalModeForce u q β=ᵐ[volume.restrict (Ioo (0:ℝ) 1)]
      S.classicalModeAngularHeightForce q 4 v w):=by
  constructor
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo,S.jacobi_sin_moments_physical_components u q β,
      V.measured,W.measured] with t T X Y Z
    obtain ⟨A,B⟩:=X
    rw [←Y] at A
    rw [←Z] at B
    have P:0≤angularWeight t:=(one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (ang_pos T))).le
    unfold SmallActualCovariantRadialSolution.jacobiSpatialModeForce scaledJacobiSpatialModeForce
      SmallActualCovariantRadialSolution.modeBasisCosMoment SmallActualCovariantRadialSolution.classicalModeAngularHeightForce
    rw [radial_jacobi_angular_column_two,A,B,←S.mode_jacobi_coefficient_exact 2 2 T,
      ←S.mode_jacobi_coefficient_exact 4 2 T]
    linear_combination
      (q:ℝ)^2*(S.modeJacobiCoefficient 2 2 t*v t+S.modeJacobiCoefficient 4 2 t*w t)*sq_sqrt P
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo,S.jacobi_sin_moments_physical_components u q β,
      V.measured,W.measured] with t T X Y Z
    obtain ⟨A,B⟩:=X
    rw [←Y] at A
    rw [←Z] at B
    have P:0≤angularWeight t:=(one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (ang_pos T))).le
    unfold SmallActualCovariantRadialSolution.jacobiTemporalModeForce scaledJacobiTemporalModeForce
      SmallActualCovariantRadialSolution.classicalModeAngularHeightForce
    rw [radial_jacobi_angular_column_four,A,B,←S.mode_jacobi_coefficient_exact 2 4 T,
      ←S.mode_jacobi_coefficient_exact 4 4 T]
    linear_combination
      (q:ℝ)^2*(S.modeJacobiCoefficient 2 4 t*v t+S.modeJacobiCoefficient 4 4 t*w t)*sq_sqrt P

#print axioms SmallActualCovariantRadialSolution.actual_mode_angular_height_force_exact
end AdS4CFT3.DiskQES.Covariant
