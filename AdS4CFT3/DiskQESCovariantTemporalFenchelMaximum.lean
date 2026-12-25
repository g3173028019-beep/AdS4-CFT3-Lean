import AdS4CFT3.DiskQESCovariantTemporalDualInverse

/-! # Exact temporal Fenchel maximum and coercive local saddle gap

For fixed spatial shape and any supplied finite temporal conjugate
current w, the unique strictly spacelike inverse maximizes the
actual square-root Gram density plus w⋅v. The maximum is
√[C(1+Q*(w)/α)]. A pointwise supporting-square-root bound
gives the sharper strict quadratic gap
≥ α Q(v−v*)/(2√D(v*)); the mixed minor square is retained.
This is the exact finite temporal normal maximization part
of the Lorentzian saddle, with no spatial joint extremum
or complete arbitrary-state QES asserted.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskQES.Covariant
open AnnularRT AnnularHRT

def temporalTiltedGram (t h p q r a v z : ℝ):ℝ:=
  sqrt (determinant t h p q v z)+r*v+a*z

theorem temporal_quadratic_difference (t p q a b c d : ℝ):
    temporalQuadratic t p q c d-temporalQuadratic t p q a b=
      2*temporalBilinear t p q a b (c-a) (d-b)+temporalQuadratic t p q (c-a) (d-b) := by
  unfold temporalQuadratic temporalBilinear K minor
  ring

theorem temporal_determinant_difference (t h p q a b c d : ℝ):
    determinant t h p q c d-determinant t h p q a b=
      -redshift h*(2*temporalBilinear t p q a b (c-a) (d-b)+
        temporalQuadratic t p q (c-a) (d-b)) := by
  rw [temporal_determinant_exact,temporal_determinant_exact]
  have E:=temporal_quadratic_difference t p q a b c d
  nlinarith only [congrArg (fun z=>redshift h*z) E]

theorem sqrt_temporal_support {x y : ℝ} (X : 0≤x) (Y : 0<y):
    sqrt x-sqrt y≤(x-y)/(2*sqrt y) := by
  apply (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) (sqrt_pos.mpr Y))).mpr
  have A:=sq_sqrt X
  have B:=sq_sqrt Y.le
  nlinarith only [A,B,sq_nonneg (sqrt x-sqrt y)]

theorem temporal_conjugate_tilted_gram_gap {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (h p q r a : ℝ) {v z : ℝ} (V : 0≤determinant t h p q v z):
    let x:=temporalConjugateInverseRadial t h p q r a
    let y:=temporalConjugateInverseAngular t h p q r a
    redshift h*temporalQuadratic t p q (v-x) (z-y)/(2*sqrt (determinant t h p q x y))≤
      temporalTiltedGram t h p q r a x y-temporalTiltedGram t h p q r a v z := by
  dsimp only
  let x:=temporalConjugateInverseRadial t h p q r a
  let y:=temporalConjugateInverseAngular t h p q r a
  let D:=sqrt (determinant t h p q x y)
  have P:0<determinant t h p q x y:=temporal_conjugate_inverse_strictly_spacelike T h p q r a
  have P0:0<D:=sqrt_pos.mpr P
  obtain ⟨R,A⟩:=temporal_conjugate_inverse_momenta T h p q r a
  change redshift h*temporalMatrixRadial t p q x y/D=r at R
  change redshift h*temporalMatrixAngular t p q x y/D=a at A
  have R0: redshift h*temporalMatrixRadial t p q x y=r*D:=(div_eq_iff P0.ne').mp R
  have A0: redshift h*temporalMatrixAngular t p q x y=a*D:=(div_eq_iff P0.ne').mp A
  have B:=sqrt_temporal_support V P
  rw [temporal_determinant_difference] at B
  rw [temporal_bilinear_matrix_pair] at B
  have Q: redshift h*(2*((v-x)*temporalMatrixRadial t p q x y+
      (z-y)*temporalMatrixAngular t p q x y)+temporalQuadratic t p q (v-x) (z-y))=
      2*D*(r*(v-x)+a*(z-y))+redshift h*temporalQuadratic t p q (v-x) (z-y):=by
    nlinarith only [congrArg (fun k=>2*(v-x)*k) R0,congrArg (fun k=>2*(z-y)*k) A0]
  change sqrt (determinant t h p q v z)-D≤
    (-redshift h*(2*((v-x)*temporalMatrixRadial t p q x y+
      (z-y)*temporalMatrixAngular t p q x y)+temporalQuadratic t p q (v-x) (z-y)))/(2*D) at B
  rw [neg_mul,Q] at B
  have E: -(2*D*(r*(v-x)+a*(z-y))+redshift h*temporalQuadratic t p q (v-x) (z-y))/(2*D)=
      -(r*(v-x)+a*(z-y))-redshift h*temporalQuadratic t p q (v-x) (z-y)/(2*D):=by
    field_simp [P0.ne'] <;> ring
  rw [E] at B
  change redshift h*temporalQuadratic t p q (v-x) (z-y)/(2*D)≤
    temporalTiltedGram t h p q r a x y-temporalTiltedGram t h p q r a v z
  unfold temporalTiltedGram
  change _≤D+r*x+a*y-(sqrt (determinant t h p q v z)+r*v+a*z)
  linarith only [B]

theorem temporal_conjugate_tilted_gram_maximum {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (h p q r a : ℝ):
    temporalTiltedGram t h p q r a (temporalConjugateInverseRadial t h p q r a)
      (temporalConjugateInverseAngular t h p q r a)=
      sqrt (spatialGramFactor t p q*(1+temporalDualQuadratic t p q r a/redshift h)) := by
  have α:=temporal_redshift_positive h
  have Q:=temporal_dual_quadratic_nonneg T p q r a
  have C:=spatial_gram_factor_pos T p q
  have D:=add_pos_of_pos_of_nonneg α Q
  have L:=temporal_conjugate_inverse_scale_positive T h p q r a
  unfold temporalTiltedGram
  rw [temporal_conjugate_inverse_root T]
  have E:redshift h*temporalDualInverseScale t h p q r a+
    r*temporalConjugateInverseRadial t h p q r a+a*temporalConjugateInverseAngular t h p q r a=
    temporalDualInverseScale t h p q r a*(redshift h+temporalDualQuadratic t p q r a):=by
    unfold temporalConjugateInverseRadial temporalConjugateInverseAngular temporalDualQuadratic
    ring
  rw [E]
  apply (sq_eq_sq₀ (mul_nonneg L.le D.le) (sqrt_nonneg _)).mp
  rw [mul_pow,sq_sqrt (mul_nonneg C.le (add_nonneg zero_le_one (div_nonneg Q α.le)))]
  unfold temporalDualInverseScale
  rw [sq_sqrt (div_nonneg C.le (mul_nonneg α.le D.le))]
  field_simp [α.ne',D.ne']

theorem temporal_tilted_maximum_unique {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (h p q r a : ℝ) {v z : ℝ} (V : 0≤determinant t h p q v z):
    temporalTiltedGram t h p q r a v z≤
      sqrt (spatialGramFactor t p q*(1+temporalDualQuadratic t p q r a/redshift h)) ∧
    (temporalTiltedGram t h p q r a v z=
      sqrt (spatialGramFactor t p q*(1+temporalDualQuadratic t p q r a/redshift h))→
      v=temporalConjugateInverseRadial t h p q r a ∧ z=temporalConjugateInverseAngular t h p q r a) := by
  have B:=temporal_conjugate_tilted_gram_gap T h p q r a V
  dsimp only at B
  rw [temporal_conjugate_tilted_gram_maximum T] at B
  have α:=temporal_redshift_positive h
  have X:=temporal_conjugate_inverse_strictly_spacelike T h p q r a
  have N:0≤redshift h*temporalQuadratic t p q (v-temporalConjugateInverseRadial t h p q r a)
    (z-temporalConjugateInverseAngular t h p q r a)/
      (2*sqrt (determinant t h p q (temporalConjugateInverseRadial t h p q r a)
        (temporalConjugateInverseAngular t h p q r a))):=
    div_nonneg (mul_nonneg α.le (temporal_quadratic_nonneg T _ _ _ _)) (mul_nonneg (by norm_num) (sqrt_nonneg _))
  refine ⟨by linarith only [B,N],?_⟩
  intro Z
  by_contra! D
  have V0: v-temporalConjugateInverseRadial t h p q r a≠0 ∨ z-temporalConjugateInverseAngular t h p q r a≠0:=
    by
      by_cases E:v=temporalConjugateInverseRadial t h p q r a
      · exact Or.inr (sub_ne_zero.mpr (D E))
      · exact Or.inl (sub_ne_zero.mpr E)
  have P:0<redshift h*temporalQuadratic t p q (v-temporalConjugateInverseRadial t h p q r a)
    (z-temporalConjugateInverseAngular t h p q r a)/
      (2*sqrt (determinant t h p q (temporalConjugateInverseRadial t h p q r a)
        (temporalConjugateInverseAngular t h p q r a))):=
    div_pos (mul_pos α (temporal_quadratic_positive T _ _ _ _ V0)) (mul_pos (by norm_num) (sqrt_pos.mpr X))
  linarith only [B,Z,P]

#print axioms temporal_tilted_maximum_unique
end AdS4CFT3.DiskQES.Covariant
