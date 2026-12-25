import AdS4CFT3.DiskQESCovariantTemporalDualNormIntegrable

/-! # Physical Cauchy inequality for the full finite temporal metric

The same determinant C=1+K of the temporal quadratic matrix
governs the Gram identity for two tangent vectors. The mixed
minor and radial/angular weights are essential. This yields both
the exact Cauchy estimate and the triangle inequality in the
true temporal metric, which govern admissible perturbations
and actual momentum pairings.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskQES.Covariant
open AnnularRT AnnularHRT

theorem temporal_bilinear_gram_identity {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (p q a b c d : ℝ):
    temporalQuadratic t p q a b*temporalQuadratic t p q c d-
      (temporalBilinear t p q a b c d)^2=spatialGramFactor t p q*(a*d-b*c)^2 := by
  unfold temporalQuadratic temporalBilinear spatialGramFactor K minor
  field_simp [(ang_pos T).ne'] <;> ring

theorem temporal_bilinear_cauchy {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (p q a b c d : ℝ):
    |temporalBilinear t p q a b c d|≤sqrt (temporalQuadratic t p q a b)*sqrt (temporalQuadratic t p q c d) := by
  have X:=temporal_quadratic_nonneg T p q a b
  have Y:=temporal_quadratic_nonneg T p q c d
  have C:=spatial_gram_factor_pos T p q
  have E:=temporal_bilinear_gram_identity T p q a b c d
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))).mp
  rw [sq_abs,mul_pow,sq_sqrt X,sq_sqrt Y]
  linarith only [E,mul_nonneg C.le (sq_nonneg (a*d-b*c))]

theorem temporal_quadratic_triangle {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (p q a b c d : ℝ):
    sqrt (temporalQuadratic t p q (a+c) (b+d))≤
      sqrt (temporalQuadratic t p q a b)+sqrt (temporalQuadratic t p q c d) := by
  have X:=temporal_quadratic_nonneg T p q a b
  have Y:=temporal_quadratic_nonneg T p q c d
  have Z:=temporal_quadratic_nonneg T p q (a+c) (b+d)
  have E:temporalQuadratic t p q (a+c) (b+d)=temporalQuadratic t p q a b+
    2*temporalBilinear t p q a b c d+temporalQuadratic t p q c d:=by
      unfold temporalQuadratic temporalBilinear K minor
      ring
  have C:temporalBilinear t p q a b c d≤sqrt (temporalQuadratic t p q a b)*sqrt (temporalQuadratic t p q c d):=
    (le_abs_self _).trans (temporal_bilinear_cauchy T p q a b c d)
  apply (sq_le_sq₀ (sqrt_nonneg _) (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))).mp
  rw [sq_sqrt Z]
  nlinarith only [E,C,sq_sqrt X,sq_sqrt Y]

theorem temporal_redshifted_quadratic_triangle {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (h p q a b c d : ℝ):
    sqrt (redshift h*temporalQuadratic t p q (a+c) (b+d))≤
      sqrt (redshift h*temporalQuadratic t p q a b)+sqrt (redshift h*temporalQuadratic t p q c d) := by
  have H:0≤redshift h:=(temporal_redshift_positive h).le
  simp only [sqrt_mul H,←mul_add]
  exact mul_le_mul_of_nonneg_left (temporal_quadratic_triangle T p q a b c d) (sqrt_nonneg _)

theorem temporal_direction_small_gap_feasible {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (h p q a b c d : ℝ)
    (U : sqrt (redshift h*temporalQuadratic t p q a b)+sqrt (redshift h*temporalQuadratic t p q c d)≤
      sqrt (spatialGramFactor t p q)):
    0≤determinant t h p q (a+c) (b+d) ∧ 0≤determinant t h p q (a-c) (b-d) := by
  have C:0≤spatialGramFactor t p q:=(spatial_gram_factor_pos T p q).le
  have α:0≤redshift h:=(temporal_redshift_positive h).le
  constructor
  · have E: sqrt (redshift h*temporalQuadratic t p q (a+c) (b+d))≤sqrt (spatialGramFactor t p q):=
      (temporal_redshifted_quadratic_triangle T h p q a b c d).trans U
    have Q:= (sqrt_le_sqrt_iff C).mp E
    rw [temporal_determinant_exact]
    unfold spatialGramFactor at Q
    exact sub_nonneg.mpr Q
  · have X:temporalQuadratic t p q (-c) (-d)=temporalQuadratic t p q c d:=by
      unfold temporalQuadratic K minor;ring
    have E:=temporal_redshifted_quadratic_triangle T h p q a b (-c) (-d)
    rw [X,←sub_eq_add_neg,←sub_eq_add_neg] at E
    have Q: redshift h*temporalQuadratic t p q (a-c) (b-d)≤spatialGramFactor t p q:=
      (sqrt_le_sqrt_iff C).mp (E.trans U)
    rw [temporal_determinant_exact]
    unfold spatialGramFactor at Q
    exact sub_nonneg.mpr Q

#print axioms temporal_bilinear_cauchy
#print axioms temporal_direction_small_gap_feasible
end AdS4CFT3.DiskQES.Covariant
