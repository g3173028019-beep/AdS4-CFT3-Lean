import AdS4CFT3.DiskQESCovariantTemporalFenchelMaximum

/-! # Exact finite relative temporal loss of the covariant disk

For fixed spatial height the static Gram density is √C/t²;
the true covariant temporal loss is (√C−√D)/t². The exact
mixed-minor identity bounds Q(v) by C times the ordinary
temporal Jacobi slope norm. Rationalizing the square root
then bounds the loss by α√C times the true weighted temporal
energy. A bounded spatial shape and scaled slope therefore
allow genuine integrated relative temporal area, even as the
temporal determinant approaches the spacelike boundary.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskQES.Covariant
open AnnularRT AnnularHRT

def temporalPhysicalLoss (t h p q a b : ℝ):ℝ:=
  (sqrt (spatialGramFactor t p q)-sqrt (determinant t h p q a b))/t^2

theorem spatial_temporal_minor_identity {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (p q a b : ℝ):
    K t p q*K t a b-(minor p q a b)^2=(ang t*p*a+q*b/ang t)^2 := by
  unfold K minor
  field_simp [(ang_pos T).ne']
  ring

theorem temporal_quadratic_upper_spatial_gram {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (p q a b : ℝ):
    temporalQuadratic t p q a b≤spatialGramFactor t p q*K t a b := by
  have E:=spatial_temporal_minor_identity T p q a b
  unfold temporalQuadratic spatialGramFactor
  nlinarith only [E,sq_nonneg (ang t*p*a+q*b/ang t)]

theorem temporal_physical_loss_rationalized {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (h p q a b : ℝ)
    (V : 0≤determinant t h p q a b):
    temporalPhysicalLoss t h p q a b=
      redshift h*temporalQuadratic t p q a b/
      (t^2*(sqrt (spatialGramFactor t p q)+sqrt (determinant t h p q a b))) := by
  have C:=spatial_gram_factor_pos T p q
  have B:0<sqrt (spatialGramFactor t p q)+sqrt (determinant t h p q a b):=
    add_pos_of_pos_of_nonneg (sqrt_pos.mpr C) (sqrt_nonneg _)
  have X:=sq_sqrt C.le
  have Y:=sq_sqrt V
  have D:determinant t h p q a b=spatialGramFactor t p q-redshift h*temporalQuadratic t p q a b:=
    temporal_determinant_exact _ _ _ _ _ _
  unfold temporalPhysicalLoss
  field_simp [T.1.ne',B.ne']
  nlinarith only [X,Y,D]

theorem temporal_physical_loss_nonneg {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (h p q a b : ℝ)
    (V : 0≤determinant t h p q a b):
    0≤temporalPhysicalLoss t h p q a b := by
  rw [temporal_physical_loss_rationalized T h p q a b V]
  exact div_nonneg (mul_nonneg (temporal_redshift_positive h).le (temporal_quadratic_nonneg T _ _ _ _))
    (mul_nonneg (sq_nonneg _) (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)))

theorem temporal_physical_loss_upper_energy {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (h p q a b : ℝ)
    (V : 0≤determinant t h p q a b):
    temporalPhysicalLoss t h p q a b≤redshift h*sqrt (spatialGramFactor t p q)*
      (K t a b/t^2) := by
  have α:=temporal_redshift_positive h
  have C:=spatial_gram_factor_pos T p q
  have K0:=K_nonneg T a b
  have B:0<sqrt (spatialGramFactor t p q):=sqrt_pos.mpr C
  rw [temporal_physical_loss_rationalized T h p q a b V]
  calc
    _≤redshift h*temporalQuadratic t p q a b/(t^2*sqrt (spatialGramFactor t p q)):=by
      apply div_le_div_of_nonneg_left
        (mul_nonneg α.le (temporal_quadratic_nonneg T _ _ _ _))
        (mul_pos (sq_pos_of_pos T.1) B)
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sqrt_nonneg _)) (sq_nonneg _)
    _≤redshift h*(spatialGramFactor t p q*K t a b)/(t^2*sqrt (spatialGramFactor t p q)):=by
      apply div_le_div_of_nonneg_right _ (mul_nonneg (sq_nonneg _) B.le)
      exact mul_le_mul_of_nonneg_left (temporal_quadratic_upper_spatial_gram T p q a b) α.le
    _=redshift h*sqrt (spatialGramFactor t p q)*(K t a b/t^2):=by
      field_simp [T.1.ne',B.ne']
      rw [sq_sqrt C.le]
      ring

theorem temporal_physical_loss_static_zero {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (h p q : ℝ):
    temporalPhysicalLoss t h p q 0 0=0 := by
  unfold temporalPhysicalLoss spatialGramFactor
  rw [static_limit,sub_self,zero_div]

#print axioms temporal_physical_loss_upper_energy
end AdS4CFT3.DiskQES.Covariant
