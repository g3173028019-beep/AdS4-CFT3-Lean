import AdS4CFT3.DiskQESCovariantTemporalBoundedTestMomentum

/-! # Genuine admissible compact/local test scaling

On any measured chart subset where the actual optimal weak
spacelike determinant has a positive lower bound, bounded
scaled physical test gradients supported there can be
multiplied by a uniform positive small parameter to make
both signed changes feasible. The actual causal radius
difference is bounded below by D/(2√Cmax). The complement
is unchanged. This is a concrete local condition, not a
global uniform-spacelikeness assumption on the optimizer.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT

theorem temporal_causal_radius_gap_lower {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (h p q a b C0 δ : ℝ) (C : spatialGramFactor t p q≤C0)
    (D : δ≤determinant t h p q a b) (δ0 : 0<δ):
    δ/(2*sqrt C0)≤sqrt (spatialGramFactor t p q)-sqrt (redshift h*temporalQuadratic t p q a b) := by
  let x:=spatialGramFactor t p q
  let y:=redshift h*temporalQuadratic t p q a b
  have X:0<x:=spatial_gram_factor_pos T p q
  have Y:0≤y:=mul_nonneg (temporal_redshift_positive h).le (temporal_quadratic_nonneg T _ _ _ _)
  have Q:δ≤x-y:=by
    rw [temporal_determinant_exact] at D
    exact D
  have XY:y≤x:=by linarith only [Q,δ0]
  have N:0<sqrt x+sqrt y:=add_pos_of_pos_of_nonneg (sqrt_pos.mpr X) (sqrt_nonneg _)
  have E:0≤sqrt x-sqrt y:=sub_nonneg.mpr (sqrt_le_sqrt XY)
  have L:sqrt x+sqrt y≤2*sqrt C0:=by
    linarith only [sqrt_le_sqrt C,sqrt_le_sqrt (XY.trans C)]
  have J:δ≤(sqrt x-sqrt y)*(sqrt x+sqrt y):=by nlinarith only [Q,sq_sqrt X.le,sq_sqrt Y]
  exact (div_le_iff₀ (mul_pos (by norm_num) (sqrt_pos.mpr (X.trans_le C)))).mpr
    (J.trans (mul_le_mul_of_nonneg_left L E))

theorem temporal_redshifted_scaled_test_radius {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (h p q c d hi C0 m : ℝ) (hi0 : 0≤hi) (m0 : 0≤m)
    (A : redshift h≤hi) (C : spatialGramFactor t p q≤C0) (K0 : K t c d≤m^2*t^2):
    sqrt (redshift h*temporalQuadratic t p q c d)≤sqrt (hi*C0)*m := by
  have C1:0≤C0:=(spatial_gram_factor_pos T p q).le.trans C
  have Q:temporalQuadratic t p q c d≤C0*(m^2*t^2):=
    (temporal_quadratic_upper_spatial_gram T p q c d).trans
      (mul_le_mul C K0 (K_nonneg T c d) C1)
  have L:=sqrt_le_sqrt (mul_le_mul A Q (temporal_quadratic_nonneg T _ _ _ _) hi0)
  have R:sqrt (hi*(C0*(m^2*t^2)))=sqrt (hi*C0)*(m*t):=by
    rw [←mul_assoc,sqrt_mul (mul_nonneg hi0 C1),sqrt_mul (sq_nonneg m),sqrt_sq m0,sqrt_sq T.1.le]
  rw [R] at L
  exact L.trans (by
    have E:m*t≤m:=by simpa only [mul_one] using mul_le_mul_of_nonneg_left T.2.le m0
    exact mul_le_mul_of_nonneg_left E (sqrt_nonneg _))

def weakTemporalTestLocalizedGap (h : ℝ→ℝ→ℝ) (u z : DiskEnergyHilbert) (δ : ℝ):Prop:=
  ∀ᵐx ∂diskMeasure,
    δ≤weakTemporalDeterminant h u x ∨
      (weakUnweightedR z x=0 ∧ weakUnweightedA z x=0)

theorem actual_weak_temporal_local_test_scaled_admissible {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) {u z : DiskEnergyHilbert}
    (U : u∈weakTemporalSpacelikeDomain h) {m δ : ℝ} (m0 : 0≤m) (δ0 : 0<δ)
    (Z : weakTemporalBoundedScaledTest z m) (G : weakTemporalTestLocalizedGap h u z δ):
    ∃s:ℝ,0<s ∧ weakTemporalSmallGapDirection h u (s • z) := by
  let C0:=1+B
  let K0:=sqrt (hi*C0)*m
  let s:=δ/(2*sqrt C0*(1+K0))
  have C1:0<C0:=by unfold C0;linarith only [S.scaledNonneg]
  have K1:0≤K0:=mul_nonneg (sqrt_nonneg _) m0
  have s0:0<s:=div_pos δ0 (mul_pos (mul_pos (by norm_num) (sqrt_pos.mpr C1)) (by linarith only [K1]))
  refine ⟨s,s0,?_⟩
  obtain ⟨XR,XA⟩:=weak_temporal_unweighted_scale s z
  unfold weakTemporalSmallGapDirection weakTemporalTestLocalizedGap weakTemporalBoundedScaledTest at *
  change ∀ᵐx ∂diskMeasure,0≤weakTemporalDeterminant h u x at U
  filter_upwards [Z,G,XR,XA,U,S.scaledBound,S.redshiftUpper,ae_actual_depth] with x Z0 G0 R A U0 C α T
  let H:=measuredGraphHeight h x
  let p:=measuredGraphR h x
  let q:=measuredGraphA h x
  let a:=weakUnweightedR u x
  let b:=weakUnweightedA u x
  let c:=weakUnweightedR z x
  let d:=weakUnweightedA z x
  have C2:spatialGramFactor x.1 p q≤C0:=by unfold spatialGramFactor C0;linarith only [C]
  have K2:sqrt (redshift H*temporalQuadratic x.1 p q c d)≤K0:=
    temporal_redshifted_scaled_test_radius T H p q c d hi C0 m S.redshiftUpperPos.le m0 α C2 Z0
  rw [R,A]
  change sqrt (redshift H*temporalQuadratic x.1 p q a b)+sqrt (redshift H*temporalQuadratic x.1 p q (s*c) (s*d))≤_
  have W:sqrt (redshift H*temporalQuadratic x.1 p q (s*c) (s*d))=
    s*sqrt (redshift H*temporalQuadratic x.1 p q c d):=by
    rw [temporal_quadratic_homogeneous]
    rw [show redshift H*(s^2*temporalQuadratic x.1 p q c d)=s^2*(redshift H*temporalQuadratic x.1 p q c d) by ring]
    rw [sqrt_mul (sq_nonneg s),sqrt_sq s0.le]
  rw [W]
  obtain D|⟨c0,d0⟩:=G0
  · have L:=temporal_causal_radius_gap_lower T H p q a b C0 δ C2 D δ0
    have X:s*K0≤δ/(2*sqrt C0):=by
      have M0:0<2*sqrt C0:=mul_pos (by norm_num) (sqrt_pos.mpr C1)
      unfold s
      apply (le_div_iff₀ M0).mpr
      field_simp [M0.ne',show 1+K0≠0 by linarith only [K1]]
      nlinarith only [δ0]
    linarith only [L,X,mul_le_mul_of_nonneg_left K2 s0.le]
  · change c=0 at c0
    change d=0 at d0
    rw [c0,d0]
    have E:temporalQuadratic x.1 p q 0 0=0:=by unfold temporalQuadratic K minor;ring
    rw [E,mul_zero,sqrt_zero,mul_zero,add_zero]
    apply sqrt_le_sqrt
    unfold weakTemporalDeterminant at U0
    rw [temporal_determinant_exact] at U0
    unfold spatialGramFactor
    exact sub_nonneg.mp U0

#print axioms actual_weak_temporal_local_test_scaled_admissible
end AdS4CFT3.DiskQES.Covariant
