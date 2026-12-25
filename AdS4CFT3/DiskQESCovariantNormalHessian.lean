import AdS4CFT3.DiskQESCovariantNormalHessianNumerator

/-! # Exact finite covariant second variation and height-direction obstruction

The genuine two-normal square-root Lorentzian area has
second derivative (D D₂−D₁²)/(t² D^(3/2)), where D₁ and D₂
are the explicitly derived half determinant first and second
derivatives. Both redshift derivatives and mixed minor
second jets are retained. In particular at nonzero temporal
slope the isolated spatial height direction has *negative*
curvature even if spatial slope directions are elliptic.
Thus joint height/gradient convexity is not a valid general
existence argument; a genuine local stability criterion
must control the actual height terms.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open AnnularRT AnnularHRT

theorem covariant_normal_first_variation_half_eq {t : ℝ} (T : 0<t) (h p q a b k r s u v : ℝ)
    (D : 0<determinant t h p q a b):
    covariantNormalFirstVariationDensity t h p q a b k r s u v=
      covariantDetFirstHalf t h p q a b k r s u v/sqrt (determinant t h p q a b)/t^2 := by
  rw [covariant_normal_det_first_half_eq]
  unfold covariantNormalFirstVariationDensity explicitSpatialHeightForce spatialConjugateMomentumR spatialConjugateMomentumA
  ring

def covariantNormalSecondVariationDensity (t h p q a b k r s u v : ℝ):ℝ:=
  (determinant t h p q a b*covariantDetSecondHalf t h p q a b k r s u v-
    (covariantDetFirstHalf t h p q a b k r s u v)^2)/
    (t^2*(sqrt (determinant t h p q a b))^3)

theorem actual_covariant_normal_line_area_second_variation {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (h p q a b k r s u v : ℝ) (D : 0<determinant t h p q a b):
    HasDerivAt (deriv (fun l=>temporalFixedSpatialAreaDensity t (h+l*k) (p+l*r) (q+l*s) (a+l*u) (b+l*v)))
      (covariantNormalSecondVariationDensity t h p q a b k r s u v) 0 := by
  let d:=determinant t h p q a b
  let L:=covariantDetFirstHalf t h p q a b k r s u v
  let M:=covariantDetSecondHalf t h p q a b k r s u v
  have E:=actual_covariant_determinant_line_first_variation t h p q a b k r s u v
  rw [←covariant_normal_det_first_half_eq] at E
  have F:HasDerivAt (fun l=>sqrt (determinant t (h+l*k) (p+l*r) (q+l*s) (a+l*u) (b+l*v))) (L/sqrt d) 0:=by
    have D0:determinant t (h+0*k) (p+0*r) (q+0*s) (a+0*u) (b+0*v)≠0:=by
      simpa only [zero_mul,add_zero] using D.ne'
    convert E.sqrt D0 using 1 <;> simp only [zero_mul,add_zero]
    <;> change L/sqrt d=2*L/(2*sqrt d)
    <;> field_simp [(sqrt_pos.mpr D).ne']
  have J:=covariant_normal_det_first_half_hasDerivAt t h p q a b k r s u v
  have D0:sqrt (determinant t (h+0*k) (p+0*r) (q+0*s) (a+0*u) (b+0*v))≠0:=by
    simpa only [zero_mul,add_zero] using (sqrt_pos.mpr D).ne'
  have Q:HasDerivAt (fun l=>(covariantDetFirstHalf t (h+l*k) (p+l*r) (q+l*s) (a+l*u) (b+l*v) k r s u v)/
    sqrt (determinant t (h+l*k) (p+l*r) (q+l*s) (a+l*u) (b+l*v))/t^2)
    ((M*sqrt d-L*(L/sqrt d))/(sqrt d)^2/t^2) 0:=by
    simpa only [zero_mul,add_zero] using (J.fun_div F D0).div_const (t^2)
  have X:((M*sqrt d-L*(L/sqrt d))/(sqrt d)^2/t^2)=covariantNormalSecondVariationDensity t h p q a b k r s u v:=by
    change ((M*sqrt d-L*(L/sqrt d))/(sqrt d)^2/t^2)=(d*M-L^2)/(t^2*(sqrt d)^3)
    field_simp [T.1.ne',(sqrt_pos.mpr D).ne']
    rw [sq_sqrt D.le] <;> ring
  rw [X] at Q
  apply Q.congr_of_eventuallyEq
  have C:∀ᶠl in 𝓝 (0:ℝ),0<determinant t (h+l*k) (p+l*r) (q+l*s) (a+l*u) (b+l*v):=
    E.continuousAt.eventually (by simpa only [zero_mul,add_zero] using lt_mem_nhds D)
  filter_upwards [C] with l W
  have V:=covariant_normal_area_line_variation_at T h p q a b k r s u v l W
  rw [V.deriv,covariant_normal_first_variation_half_eq T.1 _ _ _ _ _ _ _ _ _ _ W]

theorem actual_covariant_pure_height_second_negative {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (h p q a b k : ℝ) (D : 0<determinant t h p q a b)
    (V : a≠0 ∨ b≠0) (K0 : k≠0):
    covariantNormalSecondVariationDensity t h p q a b k 0 0 0 0<0 := by
  have Q:=temporal_quadratic_positive T p q a b V
  have α:0<redshift h:=by unfold redshift;positivity
  have L:0<2*k^2*temporalQuadratic t p q a b:=mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero K0)) Q
  have N:0<redshift h*(2*k^2*temporalQuadratic t p q a b):=mul_pos α L
  unfold covariantNormalSecondVariationDensity
  apply div_neg_of_neg_of_pos _ (mul_pos (sq_pos_of_pos T.1) (pow_pos (sqrt_pos.mpr D) 3))
  have M:covariantDetSecondHalf t h p q a b k 0 0 0 0= -(redshift h*(2*k^2*temporalQuadratic t p q a b)):=by
    unfold covariantDetSecondHalf normalTemporalMixFirst normalTemporalMixSecondHalf normalMinorFirst normalMinorSecondHalf
    simp [K]
  rw [M]
  exact (sub_le_self _ (sq_nonneg _)).trans_lt (mul_neg_of_pos_of_neg D (neg_neg_of_pos N))

#print axioms actual_covariant_normal_line_area_second_variation
#print axioms actual_covariant_pure_height_second_negative
end AdS4CFT3.DiskQES.Covariant
