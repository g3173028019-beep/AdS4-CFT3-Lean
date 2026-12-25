import AdS4CFT3.DiskQESCovariantExactTemporalConcavity

/-! # Exact inverse of the physical temporal Hessian matrix

For fixed spatial jets the temporal quadratic matrix has entries
M11=ang+q², M12=−pq, M22=1/ang+p². Its determinant is exactly the
positive spatial Gram factor C=1+K(t,p,q), including the mixed
minor term. The inverse and dual quadratic norm are genuine
two-component analytic formulas on the physical open disk.
They prepare the distinct temporal Legendre inversion, whose
conjugate current is unrestricted instead of the spatial
square-root area's bounded saturation disk.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskQES.Covariant
open AnnularRT AnnularHRT

def temporal11 (t q : ℝ):ℝ:=ang t+q^2
def temporal12 (p q : ℝ):ℝ:= -p*q
def temporal22 (t p : ℝ):ℝ:=1/ang t+p^2
def spatialGramFactor (t p q : ℝ):ℝ:=1+K t p q

def temporalMatrixRadial (t p q a b : ℝ):ℝ:=
  temporal11 t q*a+temporal12 p q*b

def temporalMatrixAngular (t p q a b : ℝ):ℝ:=
  temporal12 p q*a+temporal22 t p*b

def temporalDualInverseRadial (t p q r a : ℝ):ℝ:=
  (temporal22 t p*r-temporal12 p q*a)/spatialGramFactor t p q

def temporalDualInverseAngular (t p q r a : ℝ):ℝ:=
  (temporal11 t q*a-temporal12 p q*r)/spatialGramFactor t p q

def temporalDualQuadratic (t p q r a : ℝ):ℝ:=
  r*temporalDualInverseRadial t p q r a+a*temporalDualInverseAngular t p q r a

theorem spatial_gram_factor_pos {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (p q : ℝ):
    0<spatialGramFactor t p q:=by
  unfold spatialGramFactor
  exact add_pos_of_pos_of_nonneg zero_lt_one (K_nonneg T p q)

theorem temporal_matrix_determinant {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (p q : ℝ):
    temporal11 t q*temporal22 t p-(temporal12 p q)^2=spatialGramFactor t p q := by
  unfold temporal11 temporal22 temporal12 spatialGramFactor K
  field_simp [(ang_pos T).ne']
  ring

theorem temporal_quadratic_matrix_pair (t p q a b : ℝ):
    temporalQuadratic t p q a b=a*temporalMatrixRadial t p q a b+b*temporalMatrixAngular t p q a b := by
  unfold temporalQuadratic temporalMatrixRadial temporalMatrixAngular temporal11 temporal12 temporal22 K minor
  ring

theorem temporal_bilinear_matrix_pair (t p q a b c d : ℝ):
    temporalBilinear t p q a b c d=c*temporalMatrixRadial t p q a b+d*temporalMatrixAngular t p q a b := by
  unfold temporalBilinear temporalMatrixRadial temporalMatrixAngular temporal11 temporal12 temporal22 minor
  ring

theorem temporal_dual_inverse_left {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (p q r a : ℝ):
    temporalMatrixRadial t p q (temporalDualInverseRadial t p q r a) (temporalDualInverseAngular t p q r a)=r ∧
    temporalMatrixAngular t p q (temporalDualInverseRadial t p q r a) (temporalDualInverseAngular t p q r a)=a := by
  have C:=spatial_gram_factor_pos T p q
  have D:=temporal_matrix_determinant T p q
  constructor
  · unfold temporalMatrixRadial temporalDualInverseRadial temporalDualInverseAngular
    field_simp [C.ne']
    nlinarith only [congrArg (fun z=>r*z) D]
  · unfold temporalMatrixAngular temporalDualInverseRadial temporalDualInverseAngular
    field_simp [C.ne']
    nlinarith only [congrArg (fun z=>a*z) D]

theorem temporal_dual_inverse_right {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (p q a b : ℝ):
    temporalDualInverseRadial t p q (temporalMatrixRadial t p q a b) (temporalMatrixAngular t p q a b)=a ∧
    temporalDualInverseAngular t p q (temporalMatrixRadial t p q a b) (temporalMatrixAngular t p q a b)=b := by
  have C:=spatial_gram_factor_pos T p q
  have D:=temporal_matrix_determinant T p q
  constructor
  · unfold temporalMatrixRadial temporalMatrixAngular temporalDualInverseRadial
    field_simp [C.ne']
    nlinarith only [congrArg (fun z=>a*z) D]
  · unfold temporalMatrixRadial temporalMatrixAngular temporalDualInverseAngular
    field_simp [C.ne']
    nlinarith only [congrArg (fun z=>b*z) D]

theorem temporal_dual_quadratic_exact {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (p q r a : ℝ):
    temporalDualQuadratic t p q r a=
      temporalQuadratic t p q (temporalDualInverseRadial t p q r a) (temporalDualInverseAngular t p q r a) := by
  obtain ⟨U,V⟩:=temporal_dual_inverse_left T p q r a
  rw [temporal_quadratic_matrix_pair,U,V]
  unfold temporalDualQuadratic
  ring

theorem temporal_dual_quadratic_nonneg {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (p q r a : ℝ):
    0≤temporalDualQuadratic t p q r a := by
  rw [temporal_dual_quadratic_exact T]
  exact temporal_quadratic_nonneg T _ _ _ _

theorem temporal_dual_quadratic_explicit (t p q r a : ℝ):
    temporalDualQuadratic t p q r a=
      (temporal22 t p*r^2-2*temporal12 p q*r*a+temporal11 t q*a^2)/spatialGramFactor t p q := by
  unfold temporalDualQuadratic temporalDualInverseRadial temporalDualInverseAngular
  ring

#print axioms temporal_dual_inverse_left
#print axioms temporal_dual_quadratic_nonneg
end AdS4CFT3.DiskQES.Covariant
