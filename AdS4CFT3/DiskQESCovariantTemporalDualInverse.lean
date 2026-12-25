import AdS4CFT3.DiskQESCovariantTemporalDualMatrix

/-! # Unrestricted exact temporal conjugate-current inversion

At fixed spatial shape the determinant is D=C−αQ(v),
where α=exp(−2h)>0. The negative of the temporal area
momentum, with the common physical t⁻² factor removed,
is w=α Mv/√D. Every finite w admits a unique explicit
strictly spacelike inverse v=√[C/(α(α+Q*(w)))] M⁻¹w.
In particular D=Cα/(α+Q*(w)) is strictly positive for every
finite w; this is the temporal counterpart of the bounded
spatial dual current, not a joint covariant maximum claim.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskQES.Covariant
open AnnularRT AnnularHRT

def temporalDualInverseScale (t h p q r a : ℝ):ℝ:=
  sqrt (spatialGramFactor t p q/(redshift h*(redshift h+temporalDualQuadratic t p q r a)))

def temporalConjugateInverseRadial (t h p q r a : ℝ):ℝ:=
  temporalDualInverseScale t h p q r a*temporalDualInverseRadial t p q r a

def temporalConjugateInverseAngular (t h p q r a : ℝ):ℝ:=
  temporalDualInverseScale t h p q r a*temporalDualInverseAngular t p q r a

def temporalConjugateMomentumR (t h p q a b : ℝ):ℝ:=
  redshift h*temporalMatrixRadial t p q a b/sqrt (determinant t h p q a b)

def temporalConjugateMomentumA (t h p q a b : ℝ):ℝ:=
  redshift h*temporalMatrixAngular t p q a b/sqrt (determinant t h p q a b)

theorem temporal_redshift_positive (h : ℝ):0<redshift h:=sq_pos_of_pos (exp_pos _)

theorem temporal_conjugate_inverse_scale_positive {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (h p q r a : ℝ):
    0<temporalDualInverseScale t h p q r a := by
  unfold temporalDualInverseScale
  exact sqrt_pos.mpr (div_pos (spatial_gram_factor_pos T p q)
    (mul_pos (temporal_redshift_positive h) (add_pos_of_pos_of_nonneg (temporal_redshift_positive h)
      (temporal_dual_quadratic_nonneg T p q r a))))

theorem temporal_quadratic_homogeneous (t p q a b l : ℝ):
    temporalQuadratic t p q (l*a) (l*b)=l^2*temporalQuadratic t p q a b := by
  unfold temporalQuadratic K minor
  ring

theorem temporal_conjugate_inverse_determinant {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (h p q r a : ℝ):
    determinant t h p q (temporalConjugateInverseRadial t h p q r a) (temporalConjugateInverseAngular t h p q r a)=
      spatialGramFactor t p q*redshift h/(redshift h+temporalDualQuadratic t p q r a) := by
  have A:=temporal_redshift_positive h
  have Q:=temporal_dual_quadratic_nonneg T p q r a
  have B:=add_pos_of_pos_of_nonneg A Q
  have C:=spatial_gram_factor_pos T p q
  unfold temporalConjugateInverseRadial temporalConjugateInverseAngular temporalDualInverseScale
  rw [temporal_determinant_exact,temporal_quadratic_homogeneous,←temporal_dual_quadratic_exact T,
    sq_sqrt (div_nonneg C.le (mul_nonneg A.le B.le))]
  change spatialGramFactor t p q-redshift h*
    (spatialGramFactor t p q/(redshift h*(redshift h+temporalDualQuadratic t p q r a))*
      temporalDualQuadratic t p q r a)=_
  field_simp [A.ne',B.ne'] <;> ring

theorem temporal_conjugate_inverse_strictly_spacelike {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (h p q r a : ℝ):
    0<determinant t h p q (temporalConjugateInverseRadial t h p q r a) (temporalConjugateInverseAngular t h p q r a) := by
  rw [temporal_conjugate_inverse_determinant T]
  exact div_pos (mul_pos (spatial_gram_factor_pos T p q) (temporal_redshift_positive h))
    (add_pos_of_pos_of_nonneg (temporal_redshift_positive h) (temporal_dual_quadratic_nonneg T p q r a))

theorem temporal_conjugate_inverse_root {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (h p q r a : ℝ):
    sqrt (determinant t h p q (temporalConjugateInverseRadial t h p q r a) (temporalConjugateInverseAngular t h p q r a))=
      redshift h*temporalDualInverseScale t h p q r a := by
  have A:=temporal_redshift_positive h
  have B:=add_pos_of_pos_of_nonneg A (temporal_dual_quadratic_nonneg T p q r a)
  have C:=spatial_gram_factor_pos T p q
  apply (sq_eq_sq₀ (sqrt_nonneg _) (mul_nonneg A.le (temporal_conjugate_inverse_scale_positive T h p q r a).le)).mp
  rw [sq_sqrt (temporal_conjugate_inverse_strictly_spacelike T h p q r a).le,
    temporal_conjugate_inverse_determinant T,mul_pow]
  unfold temporalDualInverseScale
  rw [sq_sqrt (div_nonneg C.le (mul_nonneg A.le B.le))]
  field_simp [A.ne',B.ne']

theorem temporal_conjugate_inverse_momenta {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (h p q r a : ℝ):
    temporalConjugateMomentumR t h p q (temporalConjugateInverseRadial t h p q r a)
      (temporalConjugateInverseAngular t h p q r a)=r ∧
    temporalConjugateMomentumA t h p q (temporalConjugateInverseRadial t h p q r a)
      (temporalConjugateInverseAngular t h p q r a)=a := by
  have L:=temporal_conjugate_inverse_scale_positive T h p q r a
  have α:=temporal_redshift_positive h
  obtain ⟨U,V⟩:=temporal_dual_inverse_left T p q r a
  have E:temporalMatrixRadial t p q (temporalConjugateInverseRadial t h p q r a)
      (temporalConjugateInverseAngular t h p q r a)=temporalDualInverseScale t h p q r a*r:=by
    calc
      _=temporalDualInverseScale t h p q r a*temporalMatrixRadial t p q
        (temporalDualInverseRadial t p q r a) (temporalDualInverseAngular t p q r a):=by
          unfold temporalConjugateInverseRadial temporalConjugateInverseAngular temporalMatrixRadial
          ring
      _=_:=by rw [U]
  have F:temporalMatrixAngular t p q (temporalConjugateInverseRadial t h p q r a)
      (temporalConjugateInverseAngular t h p q r a)=temporalDualInverseScale t h p q r a*a:=by
    calc
      _=temporalDualInverseScale t h p q r a*temporalMatrixAngular t p q
        (temporalDualInverseRadial t p q r a) (temporalDualInverseAngular t p q r a):=by
          unfold temporalConjugateInverseRadial temporalConjugateInverseAngular temporalMatrixAngular
          ring
      _=_:=by rw [V]
  constructor
  · unfold temporalConjugateMomentumR
    rw [E,temporal_conjugate_inverse_root T]
    field_simp [α.ne',L.ne']
  · unfold temporalConjugateMomentumA
    rw [F,temporal_conjugate_inverse_root T]
    field_simp [α.ne',L.ne']

#print axioms temporal_conjugate_inverse_momenta
end AdS4CFT3.DiskQES.Covariant
