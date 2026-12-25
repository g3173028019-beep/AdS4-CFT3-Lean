import AdS4CFT3.DiskQESCovariantRadialJacobiZeroModeTailIntegrability

/-! # Uniform normalized radial kinetic inverse

Extract the physical radial weight from the genuine mixed
normal kinetic matrix. The remaining determinant is
uniformly ≤−1/6, by the actual signed spatial/temporal
diagonal bounds, so every normalized Cramer coefficient
is bounded globally. The original flux equations divided
by the physical weight, with the true regular height
couplings subtracted, therefore give exact normalized
radial derivative formulas.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

def SmallActualCovariantRadialSolution.normalizedKineticDet {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (t:ℝ):ℝ :=
  S.modeJacobiCoefficient 1 1 t*S.modeJacobiCoefficient 3 3 t-(S.modeJacobiCoefficient 1 3 t)^2

theorem SmallActualCovariantRadialSolution.normalized_kinetic_det_upper {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {t:ℝ} (T:t∈Ioo (0:ℝ) 1):
    S.normalizedKineticDet t≤ -(1/6:ℝ):=by
  obtain ⟨A,B⟩:=S.mode_kinetic_coefficient_sign T
  have A0:0≤S.modeJacobiCoefficient 1 1 t:=(by norm_num : (0:ℝ)≤1/2).trans A
  unfold SmallActualCovariantRadialSolution.normalizedKineticDet
  calc
    _≤S.modeJacobiCoefficient 1 1 t*S.modeJacobiCoefficient 3 3 t:=sub_le_self _ (sq_nonneg _)
    _≤S.modeJacobiCoefficient 1 1 t*(-(1/3:ℝ)):=mul_le_mul_of_nonneg_left B A0
    _≤(1/2:ℝ)*(-(1/3:ℝ)):=mul_le_mul_of_nonpos_right A (by norm_num)
    _=-(1/6:ℝ):=by norm_num

def SmallActualCovariantRadialSolution.normalizedKineticInverseCoefficient {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (i j:Fin 5) (t:ℝ):ℝ :=
  S.modeJacobiCoefficient i j t/S.normalizedKineticDet t

theorem SmallActualCovariantRadialSolution.normalized_kinetic_inverse_coefficient_measurable {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (i j:Fin 5):
    Measurable (S.normalizedKineticInverseCoefficient i j):=by
  unfold SmallActualCovariantRadialSolution.normalizedKineticInverseCoefficient SmallActualCovariantRadialSolution.normalizedKineticDet
  exact (S.mode_jacobi_coefficient_continuous i j).measurable.div
    (((S.mode_jacobi_coefficient_continuous 1 1).mul (S.mode_jacobi_coefficient_continuous 3 3)).sub
      ((S.mode_jacobi_coefficient_continuous 1 3).pow 2)).measurable

theorem SmallActualCovariantRadialSolution.normalized_kinetic_inverse_coefficient_bound {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (i j:Fin 5) {t:ℝ} (T:t∈Ioo (0:ℝ) 1):
    ‖S.normalizedKineticInverseCoefficient i j t‖≤6*‖S.closedScaledHessianPair (scaledNormalBasis i) (scaledNormalBasis j)‖:=by
  have D:=S.normalized_kinetic_det_upper T
  have D0:S.normalizedKineticDet t<0:=D.trans_lt (by norm_num)
  have D1:(1/6:ℝ)≤|S.normalizedKineticDet t|:=by rw [abs_of_neg D0];linarith only [D]
  have A:=S.actual_jacobi_coefficient_bound i j (t,0)
  unfold SmallActualCovariantRadialSolution.normalizedKineticInverseCoefficient
  rw [Real.norm_eq_abs,abs_div]
  calc
    _≤‖S.closedScaledHessianPair (scaledNormalBasis i) (scaledNormalBasis j)‖/|S.normalizedKineticDet t|:=
      div_le_div_of_nonneg_right (by exact A) (abs_nonneg _)
    _≤‖S.closedScaledHessianPair (scaledNormalBasis i) (scaledNormalBasis j)‖/(1/6:ℝ):=
      div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) D1
    _=_:=by ring

def SmallActualCovariantRadialSolution.normalizedClassicalFluxRHS {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (i:Fin 2) (v w:ℝ→ℝ) (t:ℝ):ℝ :=
  if i=0 then S.classicalModeSpatialFlux v w t/radialWeight t-
    (S.modeJacobiCoefficient 0 1 t/sqrt (radialWeight t))*v t
  else S.classicalModeTemporalFlux v w t/radialWeight t-
    (S.modeJacobiCoefficient 0 3 t/sqrt (radialWeight t))*v t

theorem SmallActualCovariantRadialSolution.classical_flux_normalized_kinetic_equations {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (v w:ℝ→ℝ) {t:ℝ} (T:t∈Ioo (0:ℝ) 1):
    S.normalizedClassicalFluxRHS 0 v w t=S.modeJacobiCoefficient 1 1 t*deriv v t+S.modeJacobiCoefficient 1 3 t*deriv w t ∧
    S.normalizedClassicalFluxRHS 1 v w t=S.modeJacobiCoefficient 1 3 t*deriv v t+S.modeJacobiCoefficient 3 3 t*deriv w t:=by
  have W:0<radialWeight t:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
  have Q:0<sqrt (radialWeight t):=sqrt_pos.mpr W
  constructor
  · unfold SmallActualCovariantRadialSolution.normalizedClassicalFluxRHS
    simp only [ite_true]
    unfold SmallActualCovariantRadialSolution.classicalModeSpatialFlux SmallActualCovariantRadialSolution.radialKineticEntry
      SmallActualCovariantRadialSolution.radialKineticHeightEntry
    have E1:radialWeight t*S.modeJacobiCoefficient 1 1 t*deriv v t/radialWeight t=
      S.modeJacobiCoefficient 1 1 t*deriv v t:=by field_simp [W.ne']
    have E2:radialWeight t*S.modeJacobiCoefficient 1 3 t*deriv w t/radialWeight t=
      S.modeJacobiCoefficient 1 3 t*deriv w t:=by field_simp [W.ne']
    rw [add_div,add_div,E1,E2]
    have E:sqrt (radialWeight t)*S.modeJacobiCoefficient 0 1 t*v t/radialWeight t=
      (S.modeJacobiCoefficient 0 1 t/sqrt (radialWeight t))*v t:=by
      field_simp [W.ne',Q.ne']
      rw [sq_sqrt W.le]
      ring
    rw [E]
    ring
  · unfold SmallActualCovariantRadialSolution.normalizedClassicalFluxRHS
    simp only [show (1:Fin 2)≠0 by decide,ite_false]
    unfold SmallActualCovariantRadialSolution.classicalModeTemporalFlux SmallActualCovariantRadialSolution.radialKineticEntry
      SmallActualCovariantRadialSolution.radialKineticHeightEntry
    have E1:radialWeight t*S.modeJacobiCoefficient 1 3 t*deriv v t/radialWeight t=
      S.modeJacobiCoefficient 1 3 t*deriv v t:=by field_simp [W.ne']
    have E2:radialWeight t*S.modeJacobiCoefficient 3 3 t*deriv w t/radialWeight t=
      S.modeJacobiCoefficient 3 3 t*deriv w t:=by field_simp [W.ne']
    rw [add_div,add_div,E1,E2]
    have E:sqrt (radialWeight t)*S.modeJacobiCoefficient 0 3 t*v t/radialWeight t=
      (S.modeJacobiCoefficient 0 3 t/sqrt (radialWeight t))*v t:=by
      field_simp [W.ne',Q.ne']
      rw [sq_sqrt W.le]
      ring
    rw [E]
    ring

theorem SmallActualCovariantRadialSolution.classical_flux_normalized_inverse_exact {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (v w:ℝ→ℝ) {t:ℝ} (T:t∈Ioo (0:ℝ) 1):
    deriv v t=S.normalizedKineticInverseCoefficient 3 3 t*S.normalizedClassicalFluxRHS 0 v w t-
      S.normalizedKineticInverseCoefficient 1 3 t*S.normalizedClassicalFluxRHS 1 v w t ∧
    deriv w t=S.normalizedKineticInverseCoefficient 1 1 t*S.normalizedClassicalFluxRHS 1 v w t-
      S.normalizedKineticInverseCoefficient 1 3 t*S.normalizedClassicalFluxRHS 0 v w t:=by
  obtain ⟨E,J⟩:=S.classical_flux_normalized_kinetic_equations v w T
  have D:(S.modeJacobiCoefficient 1 1 t*S.modeJacobiCoefficient 3 3 t-(S.modeJacobiCoefficient 1 3 t)^2)≠0:=
    ((S.normalized_kinetic_det_upper T).trans_lt (by norm_num)).ne
  obtain ⟨P,Q⟩:=radial_kinetic_inverse_exact (h1:=0) (h2:=0) (H:=0) D
    (by simpa only [zero_mul,zero_add] using E) (by simpa only [zero_mul,zero_add] using J)
  constructor
  · rw [P]
    unfold radialKineticInverseSpatial SmallActualCovariantRadialSolution.normalizedKineticInverseCoefficient
      SmallActualCovariantRadialSolution.normalizedKineticDet
    ring
  · rw [Q]
    unfold radialKineticInverseTemporal SmallActualCovariantRadialSolution.normalizedKineticInverseCoefficient
      SmallActualCovariantRadialSolution.normalizedKineticDet
    ring

#print axioms SmallActualCovariantRadialSolution.classical_flux_normalized_inverse_exact
end AdS4CFT3.DiskQES.Covariant
