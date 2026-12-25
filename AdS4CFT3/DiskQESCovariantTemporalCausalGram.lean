import AdS4CFT3.DiskQESCovariantTemporalDualMatrix

/-! # Genuine causal meaning of the exact temporal determinant inequality

The fixed-spatial two-dimensional positive Gram matrix loses a
rank-one time contribution. Nonnegative determinant alone would not
in general imply a positive semidefinite metric, but here the
rank-one structure and the exact positive spatial determinant
imply both physical diagonal entries are nonnegative. Strictly
positive determinant implies strictly positive induced metric
in every nonzero tangent direction. Thus the closed temporal
spacelike domain used in the variational construction has its
actual causal geometric meaning.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskQES.Covariant
open AnnularRT AnnularHRT

def covariantMetricRR (t h p a : ℝ):ℝ:=1/ang t+p^2-redshift h*a^2
def covariantMetricRA (h p q a b : ℝ):ℝ:=p*q-redshift h*a*b
def covariantMetricAA (t h q b : ℝ):ℝ:=ang t+q^2-redshift h*b^2

def covariantTangentNorm (t h p q a b v w : ℝ):ℝ:=
  covariantMetricRR t h p a*v^2+2*covariantMetricRA h p q a b*v*w+
    covariantMetricAA t h q b*w^2

theorem covariant_normal_gram_determinant {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (h p q a b : ℝ):
    covariantMetricRR t h p a*covariantMetricAA t h q b-(covariantMetricRA h p q a b)^2=
      determinant t h p q a b := by
  unfold covariantMetricRR covariantMetricRA covariantMetricAA determinant K minor
  field_simp [(ang_pos T).ne'] <;> ring

theorem temporal_quadratic_radial_diagonal_identity {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (p q a b : ℝ):
    temporal22 t p*temporalQuadratic t p q a b-spatialGramFactor t p q*a^2=
      (temporalMatrixAngular t p q a b)^2 := by
  have E:=temporal_matrix_determinant T p q
  rw [temporal_quadratic_matrix_pair]
  unfold temporalMatrixRadial temporalMatrixAngular
  nlinarith only [congrArg (fun z=>a^2*z) E]

theorem temporal_quadratic_angular_diagonal_identity {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (p q a b : ℝ):
    temporal11 t q*temporalQuadratic t p q a b-spatialGramFactor t p q*b^2=
      (temporalMatrixRadial t p q a b)^2 := by
  have E:=temporal_matrix_determinant T p q
  rw [temporal_quadratic_matrix_pair]
  unfold temporalMatrixRadial temporalMatrixAngular
  nlinarith only [congrArg (fun z=>b^2*z) E]

theorem covariant_spacelike_diagonal_bounds {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (h p q a b : ℝ) (D : 0≤determinant t h p q a b):
    0≤covariantMetricRR t h p a ∧ 0≤covariantMetricAA t h q b := by
  let C:=spatialGramFactor t p q
  have C0:0<C:=spatial_gram_factor_pos T p q
  have α:0<redshift h:=sq_pos_of_pos (exp_pos _)
  have R:0<temporal22 t p:=add_pos_of_pos_of_nonneg (one_div_pos.mpr (ang_pos T)) (sq_nonneg _)
  have A:0<temporal11 t q:=add_pos_of_pos_of_nonneg (ang_pos T) (sq_nonneg _)
  have Q:redshift h*temporalQuadratic t p q a b≤C:=by
    rw [temporal_determinant_exact] at D
    exact sub_nonneg.mp D
  have E:=temporal_quadratic_radial_diagonal_identity T p q a b
  have F:=temporal_quadratic_angular_diagonal_identity T p q a b
  have X:C*a^2≤temporal22 t p*temporalQuadratic t p q a b:=by
    unfold C
    linarith only [E,sq_nonneg (temporalMatrixAngular t p q a b)]
  have Y:C*b^2≤temporal11 t q*temporalQuadratic t p q a b:=by
    unfold C
    linarith only [F,sq_nonneg (temporalMatrixRadial t p q a b)]
  have X0:=mul_le_mul_of_nonneg_left X α.le
  have Y0:=mul_le_mul_of_nonneg_left Y α.le
  have XR:=mul_le_mul_of_nonneg_left Q R.le
  have YA:=mul_le_mul_of_nonneg_left Q A.le
  constructor
  · have B:C*(redshift h*a^2)≤C*temporal22 t p:=by nlinarith only [X0,XR]
    have E:=le_of_mul_le_mul_left B C0
    exact sub_nonneg.mpr E
  · have B:C*(redshift h*b^2)≤C*temporal11 t q:=by nlinarith only [Y0,YA]
    have E:=le_of_mul_le_mul_left B C0
    exact sub_nonneg.mpr E

theorem covariant_closed_spacelike_tangent_nonnegative {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (h p q a b v w : ℝ) (D : 0≤determinant t h p q a b):
    0≤covariantTangentNorm t h p q a b v w := by
  obtain ⟨R,A⟩:=covariant_spacelike_diagonal_bounds T h p q a b D
  have E:=covariant_normal_gram_determinant T h p q a b
  by_cases X:covariantMetricRR t h p a=0
  · have J:covariantMetricRA h p q a b=0:=by
      rw [X,zero_mul] at E
      have Z:(covariantMetricRA h p q a b)^2=0:=by nlinarith only [E,D,sq_nonneg (covariantMetricRA h p q a b)]
      exact sq_eq_zero_iff.mp Z
    unfold covariantTangentNorm
    rw [X,J]
    simpa only [zero_mul,mul_zero,zero_add] using mul_nonneg A (sq_nonneg w)
  · have R0:0<covariantMetricRR t h p a:=lt_of_le_of_ne R (Ne.symm X)
    have Q:covariantMetricRR t h p a*covariantTangentNorm t h p q a b v w=
      (covariantMetricRR t h p a*v+covariantMetricRA h p q a b*w)^2+
        determinant t h p q a b*w^2:=by rw [←E];unfold covariantTangentNorm;ring
    have N:0≤covariantMetricRR t h p a*covariantTangentNorm t h p q a b v w:=by
      rw [Q];exact add_nonneg (sq_nonneg _) (mul_nonneg D (sq_nonneg _))
    exact nonneg_of_mul_nonneg_right N R0

theorem covariant_strict_spacelike_tangent_positive {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (h p q a b v w : ℝ) (D : 0<determinant t h p q a b) (V : v≠0 ∨ w≠0):
    0<covariantTangentNorm t h p q a b v w := by
  obtain ⟨R,A⟩:=covariant_spacelike_diagonal_bounds T h p q a b D.le
  have E:=covariant_normal_gram_determinant T h p q a b
  have R0:0<covariantMetricRR t h p a:=by
    by_contra! Z
    have RZ:covariantMetricRR t h p a=0:=le_antisymm Z R
    rw [RZ,zero_mul] at E
    nlinarith only [E,D,sq_nonneg (covariantMetricRA h p q a b)]
  have A0:0<covariantMetricAA t h q b:=by
    by_contra! Z
    have AZ:covariantMetricAA t h q b=0:=le_antisymm Z A
    rw [AZ,mul_zero] at E
    nlinarith only [E,D,sq_nonneg (covariantMetricRA h p q a b)]
  have Q:covariantMetricRR t h p a*covariantTangentNorm t h p q a b v w=
    (covariantMetricRR t h p a*v+covariantMetricRA h p q a b*w)^2+
      determinant t h p q a b*w^2:=by rw [←E];unfold covariantTangentNorm;ring
  obtain V0|V1:=V
  · by_cases W:w=0
    · rw [W] at Q
      have P:0<(covariantMetricRR t h p a*v)^2:=sq_pos_of_ne_zero (mul_ne_zero R0.ne' V0)
      have Z:0<covariantMetricRR t h p a*covariantTangentNorm t h p q a b v 0:=by
        rw [Q];simpa using P
      rw [W]
      exact pos_of_mul_pos_right Z R0.le
    · have Z:0<covariantMetricRR t h p a*covariantTangentNorm t h p q a b v w:=by
        rw [Q];exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos D (sq_pos_of_ne_zero W))
      exact pos_of_mul_pos_right Z R0.le
  · have Z:0<covariantMetricRR t h p a*covariantTangentNorm t h p q a b v w:=by
      rw [Q];exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos D (sq_pos_of_ne_zero V1))
    exact pos_of_mul_pos_right Z R0.le

#print axioms covariant_closed_spacelike_tangent_nonnegative
#print axioms covariant_strict_spacelike_tangent_positive
end AdS4CFT3.DiskQES.Covariant
