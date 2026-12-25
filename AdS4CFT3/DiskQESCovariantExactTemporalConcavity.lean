import AdS4CFT3.DiskQESCovariantArea

/-! # Exact finite nonlinear temporal concavity of the covariant disk area

At a fixed spatial log-radius shape and fixed spatial derivatives,
the true covariant AdS₄ Gram determinant is
C−redshift(h) Q(a,b), where Q is the positive definite physical
temporal quadratic form including the mixed spatial-temporal minor
square. Its closed spacelike domain is convex, and the genuine
square-root area is strictly concave in the two temporal derivatives.
This establishes the temporal-maximization direction beyond the
linearized normal-doublet Hessian, without claiming a joint
convex spatial problem or unrestricted covariant QES existence.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskQES.Covariant
open AnnularRT AnnularHRT

def temporalQuadratic (t p q a b : ℝ):ℝ:=K t a b+(minor p q a b)^2

def temporalBilinear (t p q a b c d : ℝ):ℝ:=
  ang t*a*c+b*d/ang t+minor p q a b*minor p q c d

def temporalFixedSpatialAreaDensity (t h p q a b : ℝ):ℝ:=
  sqrt (determinant t h p q a b)/t^2

theorem temporal_determinant_exact (t h p q a b : ℝ):
    determinant t h p q a b=1+K t p q-redshift h*temporalQuadratic t p q a b := by
  unfold determinant temporalQuadratic;ring

theorem temporal_quadratic_nonneg {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (p q a b : ℝ):
    0≤temporalQuadratic t p q a b :=
  add_nonneg (K_nonneg T a b) (sq_nonneg _)

theorem temporal_quadratic_positive {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (p q a b : ℝ)
    (V : a≠0 ∨ b≠0):0<temporalQuadratic t p q a b := by
  obtain H|H:=V
  · unfold temporalQuadratic K
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (mul_pos (ang_pos T) (sq_pos_of_ne_zero H)) (div_nonneg (sq_nonneg _) (ang_pos T).le))
      (sq_nonneg _)
  · unfold temporalQuadratic K
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos (mul_nonneg (ang_pos T).le (sq_nonneg _)) (div_pos (sq_pos_of_ne_zero H) (ang_pos T)))
      (sq_nonneg _)

theorem temporal_quadratic_segment_identity (t p q a b c d s : ℝ):
    temporalQuadratic t p q ((1-s)*a+s*c) ((1-s)*b+s*d)=
      (1-s)*temporalQuadratic t p q a b+s*temporalQuadratic t p q c d-
        s*(1-s)*temporalQuadratic t p q (a-c) (b-d) := by
  unfold temporalQuadratic K minor;ring

theorem temporal_determinant_segment_identity (t h p q a b c d s : ℝ):
    determinant t h p q ((1-s)*a+s*c) ((1-s)*b+s*d)=
      (1-s)*determinant t h p q a b+s*determinant t h p q c d+
        redshift h*(s*(1-s))*temporalQuadratic t p q (a-c) (b-d) := by
  simp only [temporal_determinant_exact,temporal_quadratic_segment_identity]
  ring

theorem temporal_spacelike_segment {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (h p q : ℝ)
    {a b c d s : ℝ} (S0 : 0≤s) (S1 : s≤1)
    (A : 0≤determinant t h p q a b) (B : 0≤determinant t h p q c d):
    0≤determinant t h p q ((1-s)*a+s*c) ((1-s)*b+s*d) := by
  rw [temporal_determinant_segment_identity]
  have R:0≤redshift h:=sq_nonneg _
  exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr S1) A) (mul_nonneg S0 B))
    (mul_nonneg (mul_nonneg R (mul_nonneg S0 (sub_nonneg.mpr S1))) (temporal_quadratic_nonneg T p q _ _))

theorem temporal_spacelike_segment_strict {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (h p q : ℝ)
    {a b c d s : ℝ} (S0 : 0<s) (S1 : s<1)
    (A : 0≤determinant t h p q a b) (B : 0≤determinant t h p q c d)
    (V : a≠c ∨ b≠d):
    (1-s)*determinant t h p q a b+s*determinant t h p q c d<
      determinant t h p q ((1-s)*a+s*c) ((1-s)*b+s*d) := by
  rw [temporal_determinant_segment_identity]
  have Q:0<temporalQuadratic t p q (a-c) (b-d):=
    temporal_quadratic_positive T p q _ _ (V.imp sub_ne_zero.mpr sub_ne_zero.mpr)
  have R:0<redshift h:=sq_pos_of_pos (exp_pos _)
  exact lt_add_of_pos_right _ (mul_pos (mul_pos R (mul_pos S0 (sub_pos.mpr S1))) Q)

theorem sqrt_temporal_segment_jensen {x y s : ℝ} (X : 0≤x) (Y : 0≤y)
    (S0 : 0≤s) (S1 : s≤1):
    (1-s)*sqrt x+s*sqrt y≤sqrt ((1-s)*x+s*y) := by
  have P:0≤(1-s)*sqrt x+s*sqrt y:=add_nonneg (mul_nonneg (sub_nonneg.mpr S1) (sqrt_nonneg _)) (mul_nonneg S0 (sqrt_nonneg _))
  have Q:0≤(1-s)*x+s*y:=add_nonneg (mul_nonneg (sub_nonneg.mpr S1) X) (mul_nonneg S0 Y)
  apply (sq_le_sq₀ P (sqrt_nonneg _)).mp
  rw [sq_sqrt Q]
  have E:((1-s)*x+s*y)-((1-s)*sqrt x+s*sqrt y)^2=
      s*(1-s)*(sqrt x-sqrt y)^2:=by
    have E1:=congrArg (fun z=> (1-s)*z) (sq_sqrt X)
    have E2:=congrArg (fun z=> s*z) (sq_sqrt Y)
    nlinarith only [E1,E2]
  nlinarith only [E,mul_nonneg (mul_nonneg S0 (sub_nonneg.mpr S1)) (sq_nonneg (sqrt x-sqrt y))]

theorem actual_temporal_fixed_spatial_strict_area_concavity {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (h p q : ℝ)
    {a b c d s : ℝ} (S0 : 0<s) (S1 : s<1)
    (A : 0≤determinant t h p q a b) (B : 0≤determinant t h p q c d)
    (V : a≠c ∨ b≠d):
    (1-s)*temporalFixedSpatialAreaDensity t h p q a b+s*temporalFixedSpatialAreaDensity t h p q c d<
      temporalFixedSpatialAreaDensity t h p q ((1-s)*a+s*c) ((1-s)*b+s*d) := by
  have D:=temporal_spacelike_segment_strict T h p q S0 S1 A B V
  have L:0≤(1-s)*determinant t h p q a b+s*determinant t h p q c d:=
    add_nonneg (mul_nonneg (sub_nonneg.mpr S1.le) A) (mul_nonneg S0.le B)
  have C:= (sqrt_temporal_segment_jensen A B S0.le S1.le).trans_lt (sqrt_lt_sqrt L D)
  unfold temporalFixedSpatialAreaDensity
  convert div_lt_div_of_pos_right C (sq_pos_of_pos T.1) using 1 <;> ring

#print axioms actual_temporal_fixed_spatial_strict_area_concavity
end AdS4CFT3.DiskQES.Covariant
