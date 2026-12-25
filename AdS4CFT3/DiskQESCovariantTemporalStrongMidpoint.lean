import AdS4CFT3.DiskQESCovariantTemporalPhysicalLoss

/-! # Strong midpoint convexity of the exact relative temporal loss

The fixed-spatial determinant at the midpoint exceeds the mean
endpoint determinant by α Q(v−w)/4. Both determinants and
their mean are at most C. Rationalizing the square-root
increase and applying actual Jensen yields a uniform
pointwise strong convexity gain α Q(v−w)/(8√C t²)
for the relative temporal loss. Unlike the positive spatial
area defect, this gives genuine temporal H¹ coercivity
on the closed spacelike domain if α is bounded below and
the spatial scaled Gram factor is bounded above.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskQES.Covariant
open AnnularRT AnnularHRT

theorem temporal_determinant_upper_spatial {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (h p q a b : ℝ):
    determinant t h p q a b≤spatialGramFactor t p q := by
  rw [temporal_determinant_exact]
  exact sub_le_self _ (mul_nonneg (temporal_redshift_positive h).le (temporal_quadratic_nonneg T _ _ _ _))

theorem temporal_midpoint_determinant {t : ℝ} (h p q a b c d : ℝ):
    determinant t h p q ((a+c)/2) ((b+d)/2)=
      (determinant t h p q a b+determinant t h p q c d)/2+
        redshift h*temporalQuadratic t p q (a-c) (b-d)/4 := by
  have E:=temporal_determinant_segment_identity t h p q a b c d (1/2)
  convert E using 1 <;> ring

theorem temporal_sqrt_midpoint_gain {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (h p q a b c d : ℝ) (A : 0≤determinant t h p q a b) (B : 0≤determinant t h p q c d):
    (sqrt (determinant t h p q a b)+sqrt (determinant t h p q c d))/2+
      redshift h*temporalQuadratic t p q (a-c) (b-d)/(8*sqrt (spatialGramFactor t p q))≤
      sqrt (determinant t h p q ((a+c)/2) ((b+d)/2)) := by
  let x:=determinant t h p q a b
  let y:=determinant t h p q c d
  let z:=(x+y)/2
  let w:=determinant t h p q ((a+c)/2) ((b+d)/2)
  let C:=spatialGramFactor t p q
  have C0:0<C:=spatial_gram_factor_pos T p q
  have Z:0≤z:=div_nonneg (add_nonneg A B) (by norm_num)
  have Q:0≤redshift h*temporalQuadratic t p q (a-c) (b-d)/4:=
    div_nonneg (mul_nonneg (temporal_redshift_positive h).le (temporal_quadratic_nonneg T _ _ _ _)) (by norm_num)
  have E:w=z+redshift h*temporalQuadratic t p q (a-c) (b-d)/4:=
    temporal_midpoint_determinant h p q a b c d
  have W:0≤w:=by rw [E];exact add_nonneg Z Q
  have WC:w≤C:=temporal_determinant_upper_spatial T _ _ _ _ _
  have ZC:z≤C:=by
    have X:=temporal_determinant_upper_spatial T h p q a b
    have Y:=temporal_determinant_upper_spatial T h p q c d
    unfold z x y C
    linarith only [X,Y]
  have ZW:z≤w:=by rw [E];exact le_add_of_nonneg_right Q
  have S:sqrt z≤sqrt w:=sqrt_le_sqrt ZW
  have P:0<sqrt C:=sqrt_pos.mpr C0
  have U:sqrt w+sqrt z≤2*sqrt C:=by
    linarith only [sqrt_le_sqrt WC,sqrt_le_sqrt ZC]
  have G:w-z=(sqrt w-sqrt z)*(sqrt w+sqrt z):=by
    nlinarith only [sq_sqrt W,sq_sqrt Z]
  have B0:redshift h*temporalQuadratic t p q (a-c) (b-d)/(8*sqrt C)≤sqrt w-sqrt z:=by
    have J:=mul_le_mul_of_nonneg_left U (sub_nonneg.mpr S)
    have G0:w-z=redshift h*temporalQuadratic t p q (a-c) (b-d)/4:=by linarith only [E]
    rw [←G,G0] at J
    apply (div_le_iff₀ (mul_pos (by norm_num) P)).mpr
    nlinarith only [J]
  have J:(sqrt x+sqrt y)/2≤sqrt z:=by
    have K:=sqrt_temporal_segment_jensen A B (s:=(1/2:ℝ)) (by norm_num) (by norm_num)
    have E0:(1-(1/2:ℝ))*x+(1/2)*y=z:=by unfold z;ring
    rw [E0] at K
    linarith only [K]
  change (sqrt x+sqrt y)/2+redshift h*temporalQuadratic t p q (a-c) (b-d)/(8*sqrt C)≤sqrt w
  linarith only [J,B0]

theorem temporal_physical_loss_strong_midpoint {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (h p q a b c d : ℝ) (A : 0≤determinant t h p q a b) (B : 0≤determinant t h p q c d):
    temporalPhysicalLoss t h p q ((a+c)/2) ((b+d)/2)+
      redshift h*temporalQuadratic t p q (a-c) (b-d)/(8*sqrt (spatialGramFactor t p q)*t^2)≤
      (temporalPhysicalLoss t h p q a b+temporalPhysicalLoss t h p q c d)/2 := by
  have L:=temporal_sqrt_midpoint_gain T h p q a b c d A B
  unfold temporalPhysicalLoss
  have E:=div_le_div_of_nonneg_right L (sq_nonneg t)
  ring_nf at E ⊢
  linarith only [E]

theorem temporal_physical_loss_lower_quadratic {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (h p q a b : ℝ)
    (A : 0≤determinant t h p q a b):
    redshift h*K t a b/(2*sqrt (spatialGramFactor t p q)*t^2)≤temporalPhysicalLoss t h p q a b := by
  have C:=spatial_gram_factor_pos T p q
  have B:=temporal_determinant_upper_spatial T h p q a b
  have α:=temporal_redshift_positive h
  rw [temporal_physical_loss_rationalized T h p q a b A]
  have E1:K t a b≤temporalQuadratic t p q a b:=by
    unfold temporalQuadratic
    exact le_add_of_nonneg_right (sq_nonneg _)
  have P:0<t^2*(sqrt (spatialGramFactor t p q)+sqrt (determinant t h p q a b)):=
    mul_pos (sq_pos_of_pos T.1) (add_pos_of_pos_of_nonneg (sqrt_pos.mpr C) (sqrt_nonneg _))
  calc
    _≤redshift h*temporalQuadratic t p q a b/(2*sqrt (spatialGramFactor t p q)*t^2):=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left E1 α.le)
        (mul_nonneg (mul_nonneg (by norm_num) (sqrt_nonneg _)) (sq_nonneg _))
    _≤_:=by
      apply div_le_div_of_nonneg_left (mul_nonneg α.le (temporal_quadratic_nonneg T _ _ _ _)) P
      have E:sqrt (spatialGramFactor t p q)+sqrt (determinant t h p q a b)≤2*sqrt (spatialGramFactor t p q):=by
        linarith only [sqrt_le_sqrt B]
      nlinarith only [mul_le_mul_of_nonneg_left E (sq_nonneg t)]

#print axioms temporal_physical_loss_strong_midpoint
#print axioms temporal_physical_loss_lower_quadratic
end AdS4CFT3.DiskQES.Covariant
