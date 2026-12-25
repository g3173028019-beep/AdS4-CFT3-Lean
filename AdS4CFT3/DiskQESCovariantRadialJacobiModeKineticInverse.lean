import AdS4CFT3.DiskQESCovariantRadialJacobiModeKineticMatrix

/-! # Solve the true coupled radial Jacobi fluxes for height slopes

The radial flux of an arbitrary weak response separates
into its spatial height term and the two actual unweighted
radial derivative moments. The symmetric real 2×2 kinetic
matrix is the exact unflipped Lorentzian Hessian. Its
verified strictly negative determinant yields the actual
Cramer inverse, without discarding the mixed normal term.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem radial_jacobi_kinetic_column_one (t h p a:ℝ) (x:ScaledNormalJet):
    radialScaledHessianPair t h p a x (scaledNormalBasis 1)=
      x 0*radialScaledHessianPair t h p a (scaledNormalBasis 0) (scaledNormalBasis 1)+
      x 1*radialScaledHessianPair t h p a (scaledNormalBasis 1) (scaledNormalBasis 1)+
      x 3*radialScaledHessianPair t h p a (scaledNormalBasis 3) (scaledNormalBasis 1):=by
  unfold radialScaledHessianPair radialScaledSecondPair radialScaledFirst scaledNormalBasis
  norm_num
  ring

theorem radial_jacobi_kinetic_column_three (t h p a:ℝ) (x:ScaledNormalJet):
    radialScaledHessianPair t h p a x (scaledNormalBasis 3)=
      x 0*radialScaledHessianPair t h p a (scaledNormalBasis 0) (scaledNormalBasis 3)+
      x 1*radialScaledHessianPair t h p a (scaledNormalBasis 1) (scaledNormalBasis 3)+
      x 3*radialScaledHessianPair t h p a (scaledNormalBasis 3) (scaledNormalBasis 3):=by
  unfold radialScaledHessianPair radialScaledSecondPair radialScaledFirst scaledNormalBasis
  norm_num
  ring

theorem SmallActualCovariantRadialSolution.jacobi_mode_radial_kinetic_equations {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (q:ℕ) (β:ℝ) {t:ℝ}
    (T:t∈Ioo (0:ℝ) 1):
    S.jacobiSpatialModeFlux u q β t=
      S.radialKineticHeightEntry 1 t*S.jacobiHeightMoment u 0 q β t+
      S.radialKineticEntry 1 1 t*S.jacobiHeightRadialMoment u 0 q β t+
      S.radialKineticEntry 1 3 t*S.jacobiHeightRadialMoment u 1 q β t ∧
    S.jacobiTemporalModeFlux u q β t=
      S.radialKineticHeightEntry 3 t*S.jacobiHeightMoment u 0 q β t+
      S.radialKineticEntry 1 3 t*S.jacobiHeightRadialMoment u 0 q β t+
      S.radialKineticEntry 3 3 t*S.jacobiHeightRadialMoment u 1 q β t := by
  obtain ⟨H,M,N⟩:=S.jacobi_cos_moments_physical_components u q β t T
  have P:0≤radialWeight t:=(div_pos (ang_pos T) (sq_pos_of_pos T.1)).le
  constructor
  · unfold SmallActualCovariantRadialSolution.jacobiSpatialModeFlux scaledJacobiSpatialModeFlux
    rw [radial_jacobi_kinetic_column_one,H,M,N,
      ←S.mode_jacobi_coefficient_exact 0 1 T,←S.mode_jacobi_coefficient_exact 1 1 T,
      ←S.mode_jacobi_coefficient_exact 3 1 T]
    have M0:S.modeJacobiCoefficient 3 1 t=S.modeJacobiCoefficient 1 3 t:=by
      rw [S.mode_jacobi_coefficient_exact 3 1 T,S.mode_jacobi_coefficient_exact 1 3 T,
        radial_scaled_hessian_symmetric _ _ _ _ (scaledNormalBasis 3) (scaledNormalBasis 1)]
    rw [M0]
    unfold SmallActualCovariantRadialSolution.radialKineticEntry SmallActualCovariantRadialSolution.radialKineticHeightEntry
    have Z:=sq_sqrt P
    linear_combination
      (S.modeJacobiCoefficient 1 1 t*S.jacobiHeightRadialMoment u 0 q β t+
        S.modeJacobiCoefficient 1 3 t*S.jacobiHeightRadialMoment u 1 q β t)*Z
  · unfold SmallActualCovariantRadialSolution.jacobiTemporalModeFlux scaledJacobiTemporalModeFlux
    rw [radial_jacobi_kinetic_column_three,H,M,N,
      ←S.mode_jacobi_coefficient_exact 0 3 T,←S.mode_jacobi_coefficient_exact 1 3 T,
      ←S.mode_jacobi_coefficient_exact 3 3 T]
    unfold SmallActualCovariantRadialSolution.radialKineticEntry SmallActualCovariantRadialSolution.radialKineticHeightEntry
    have Z:=sq_sqrt P
    linear_combination
      (S.modeJacobiCoefficient 1 3 t*S.jacobiHeightRadialMoment u 0 q β t+
        S.modeJacobiCoefficient 3 3 t*S.jacobiHeightRadialMoment u 1 q β t)*Z

def radialKineticInverseSpatial (A B C h1 h2 H P Q:ℝ):ℝ :=
  ((P-h1*H)*C-B*(Q-h2*H))/(A*C-B^2)

def radialKineticInverseTemporal (A B C h1 h2 H P Q:ℝ):ℝ :=
  (A*(Q-h2*H)-B*(P-h1*H))/(A*C-B^2)

theorem radial_kinetic_inverse_exact {A B C h1 h2 H P Q g k:ℝ}
    (D:A*C-B^2≠0) (E:P=h1*H+A*g+B*k) (J:Q=h2*H+B*g+C*k):
    g=radialKineticInverseSpatial A B C h1 h2 H P Q ∧
    k=radialKineticInverseTemporal A B C h1 h2 H P Q := by
  constructor
  · unfold radialKineticInverseSpatial
    apply (eq_div_iff D).2
    rw [E,J]
    ring
  · unfold radialKineticInverseTemporal
    apply (eq_div_iff D).2
    rw [E,J]
    ring

def SmallActualCovariantRadialSolution.radialHeightSlopeInverse {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (i:Fin 2) (t H P Q:ℝ):ℝ :=
  if i=0 then radialKineticInverseSpatial (S.radialKineticEntry 1 1 t) (S.radialKineticEntry 1 3 t)
    (S.radialKineticEntry 3 3 t) (S.radialKineticHeightEntry 1 t) (S.radialKineticHeightEntry 3 t) H P Q
  else radialKineticInverseTemporal (S.radialKineticEntry 1 1 t) (S.radialKineticEntry 1 3 t)
    (S.radialKineticEntry 3 3 t) (S.radialKineticHeightEntry 1 t) (S.radialKineticHeightEntry 3 t) H P Q

theorem SmallActualCovariantRadialSolution.actual_mode_radial_height_slope_inverse {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (q:ℕ) (β:ℝ) {t:ℝ}
    (T:t∈Ioo (0:ℝ) 1) (i:Fin 2):
    S.jacobiHeightRadialMoment u i q β t=
      S.radialHeightSlopeInverse i t (S.jacobiHeightMoment u 0 q β t)
        (S.jacobiSpatialModeFlux u q β t) (S.jacobiTemporalModeFlux u q β t):=by
  obtain ⟨E,J⟩:=S.jacobi_mode_radial_kinetic_equations u q β T
  have D:(S.radialKineticEntry 1 1 t*S.radialKineticEntry 3 3 t-(S.radialKineticEntry 1 3 t)^2)≠0:=
    (S.radial_kinetic_det_negative T).ne
  obtain ⟨X,Y⟩:=radial_kinetic_inverse_exact D E J
  fin_cases i
  · exact X
  · exact Y

#print axioms SmallActualCovariantRadialSolution.actual_mode_radial_height_slope_inverse
end AdS4CFT3.DiskQES.Covariant
