import AdS4CFT3.DiskQESCovariantTemporalStrongMidpoint

/-! # Moving a null temporal gradient toward zero gives a square-root gain

For a fixed spatial graph, scale the temporal normal derivatives by
1−s, 0<s≤1. The true spacelike determinant increases, and the
loss strictly decreases whenever the original temporal gradient
is nonzero. If the original determinant vanishes, the gain in
relative temporal area is at least √s/t², hence ≥√s on the
physical open disk. This singular boundary improvement is the
mechanism that excludes positive-measure null saturation at an
optimal finite affine-state temporal maximum.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskQES.Covariant
open AnnularRT AnnularHRT

theorem temporal_scaled_determinant (t h p q a b s : ℝ):
    determinant t h p q ((1-s)*a) ((1-s)*b)=
      determinant t h p q a b+redshift h*(2*s-s^2)*temporalQuadratic t p q a b := by
  rw [temporal_determinant_exact,temporal_determinant_exact,temporal_quadratic_homogeneous]
  ring

theorem temporal_scaled_determinant_increases {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (h p q a b : ℝ)
    {s : ℝ} (S0 : 0≤s) (S1 : s≤1):
    determinant t h p q a b≤determinant t h p q ((1-s)*a) ((1-s)*b) := by
  rw [temporal_scaled_determinant]
  apply le_add_of_nonneg_right
  have P:0≤2*s-s^2:=by nlinarith only [mul_nonneg S0 (sub_nonneg.mpr S1),S0]
  exact mul_nonneg (mul_nonneg (temporal_redshift_positive h).le P) (temporal_quadratic_nonneg T _ _ _ _)

theorem temporal_scaled_loss_decreases {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (h p q a b : ℝ)
    {s : ℝ} (S0 : 0≤s) (S1 : s≤1):
    temporalPhysicalLoss t h p q ((1-s)*a) ((1-s)*b)≤temporalPhysicalLoss t h p q a b := by
  unfold temporalPhysicalLoss
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact sub_le_sub_left (sqrt_le_sqrt (temporal_scaled_determinant_increases T h p q a b S0 S1)) _

theorem temporal_scaled_null_loss_gain {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (h p q a b : ℝ)
    {s : ℝ} (S0 : 0≤s) (S1 : s≤1) (N : determinant t h p q a b=0):
    sqrt s≤temporalPhysicalLoss t h p q a b-temporalPhysicalLoss t h p q ((1-s)*a) ((1-s)*b) := by
  have A:0<redshift h:=temporal_redshift_positive h
  have C:1≤spatialGramFactor t p q:=by unfold spatialGramFactor;linarith only [K_nonneg T p q]
  have E:spatialGramFactor t p q=redshift h*temporalQuadratic t p q a b:=by
    rw [temporal_determinant_exact] at N
    exact sub_eq_zero.mp N
  have D:determinant t h p q ((1-s)*a) ((1-s)*b)=spatialGramFactor t p q*(2*s-s^2):=by
    rw [temporal_scaled_determinant,N,zero_add,E]
    ring
  have Q:0≤2*s-s^2:=by nlinarith only [mul_nonneg S0 (sub_nonneg.mpr S1),S0]
  have Z:s≤determinant t h p q ((1-s)*a) ((1-s)*b):=by
    rw [D]
    exact (by nlinarith only [mul_nonneg S0 (sub_nonneg.mpr S1)] : s≤2*s-s^2).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right C Q)
  have L:sqrt s≤sqrt (determinant t h p q ((1-s)*a) ((1-s)*b)):=sqrt_le_sqrt Z
  unfold temporalPhysicalLoss
  rw [N,sqrt_zero,sub_zero,←sub_div]
  have F:sqrt (spatialGramFactor t p q)-(sqrt (spatialGramFactor t p q)-
      sqrt (determinant t h p q ((1-s)*a) ((1-s)*b)))=
      sqrt (determinant t h p q ((1-s)*a) ((1-s)*b)):=by ring
  rw [F]
  apply (le_div_iff₀ (sq_pos_of_pos T.1)).mpr
  have J:sqrt s*t^2≤sqrt s:=by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (pow_le_one₀ T.1.le T.2.le (n:=2)) (sqrt_nonneg s)
  exact J.trans L

#print axioms temporal_scaled_null_loss_gain
end AdS4CFT3.DiskQES.Covariant
