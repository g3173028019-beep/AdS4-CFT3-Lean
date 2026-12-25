import AdS4CFT3.DiskQESCovariantRegularSpatialMomentum

/-! # Exact spatial-slope convexity with fixed height and temporal normal

For fixed logarithmic height and fixed temporal slope, the
full Lorentzian determinant is c+W(p,q) where
c=1−α K_time and W=K_space−α minor². In the strict temporal
subcritical sector c>0, the actual spatial matrix remains
positive definite, its two-dimensional Gram determinant
is c, and the square-root density is strictly convex in
the spatial slope, including its mixed-minor dependence.
This is a precise slope-only statement: height variation
changes α and must not be mistaken for joint convexity.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskQES.Covariant
open AnnularRT AnnularHRT

def spatialTemporalGap (t h a b : ℝ):ℝ:=1-redshift h*K t a b
def spatialFixedTemporalQuadratic (t h a b p q : ℝ):ℝ:=
  K t p q-redshift h*(minor p q a b)^2
def spatialFixedTemporalBilinear (t h a b p q r s : ℝ):ℝ:=
  ang t*p*r+q*s/ang t-redshift h*minor p q a b*minor r s a b

theorem spatial_fixed_temporal_det_split (t h a b p q : ℝ):
    determinant t h p q a b=spatialTemporalGap t h a b+spatialFixedTemporalQuadratic t h a b p q := by
  unfold determinant spatialTemporalGap spatialFixedTemporalQuadratic
  ring

theorem spatial_fixed_temporal_quadratic_lower {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (h a b p q : ℝ):
    spatialTemporalGap t h a b*K t p q≤spatialFixedTemporalQuadratic t h a b p q := by
  have E:=spatial_temporal_minor_identity T p q a b
  have P:=mul_nonneg (temporal_redshift_positive h).le (sq_nonneg (ang t*p*a+q*b/ang t))
  unfold spatialTemporalGap spatialFixedTemporalQuadratic
  nlinarith only [congrArg (fun v=>redshift h*v) E,P]

theorem spatial_fixed_temporal_quadratic_pos {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (h a b p q : ℝ) (C : 0<spatialTemporalGap t h a b) (V : p≠0 ∨ q≠0):
    0<spatialFixedTemporalQuadratic t h a b p q := by
  have P:0<K t p q:=by
    unfold K
    rcases V with V|V
    · exact add_pos_of_pos_of_nonneg (mul_pos (ang_pos T) (sq_pos_of_ne_zero V)) (div_nonneg (sq_nonneg _) (ang_pos T).le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (ang_pos T).le (sq_nonneg _)) (div_pos (sq_pos_of_ne_zero V) (ang_pos T))
  exact (mul_pos C P).trans_le (spatial_fixed_temporal_quadratic_lower T h a b p q)

theorem spatial_fixed_temporal_gram_identity {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (h a b p q r s : ℝ):
    spatialFixedTemporalQuadratic t h a b p q*spatialFixedTemporalQuadratic t h a b r s-
      (spatialFixedTemporalBilinear t h a b p q r s)^2=
      spatialTemporalGap t h a b*(p*s-q*r)^2 := by
  unfold spatialFixedTemporalQuadratic spatialFixedTemporalBilinear spatialTemporalGap K minor
  field_simp [(ang_pos T).ne']
  ring

theorem spatial_fixed_temporal_difference (t h a b p q r s : ℝ):
    spatialFixedTemporalQuadratic t h a b (r-p) (s-q)=
      spatialFixedTemporalQuadratic t h a b p q+spatialFixedTemporalQuadratic t h a b r s-
        2*spatialFixedTemporalBilinear t h a b p q r s := by
  unfold spatialFixedTemporalQuadratic spatialFixedTemporalBilinear K minor
  ring

theorem spatial_fixed_temporal_support {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (h a b p q r s : ℝ) (C : 0<spatialTemporalGap t h a b):
    sqrt (determinant t h p q a b)+
      spatialFixedTemporalBilinear t h a b p q (r-p) (s-q)/sqrt (determinant t h p q a b)≤
    sqrt (determinant t h r s a b) := by
  let c:=spatialTemporalGap t h a b
  let W:=fun p q=>spatialFixedTemporalQuadratic t h a b p q
  let B:=fun p q r s=>spatialFixedTemporalBilinear t h a b p q r s
  have W0 (p q:ℝ):0≤W p q:=(mul_nonneg C.le (K_nonneg T p q)).trans (spatial_fixed_temporal_quadratic_lower T h a b p q)
  have E:0<c+W p q:=add_pos_of_pos_of_nonneg C (W0 p q)
  have F:0<c+W r s:=add_pos_of_pos_of_nonneg C (W0 r s)
  have G:(c+B p q r s)^2≤(c+W p q)*(c+W r s):=by
    have A:=spatial_fixed_temporal_gram_identity T h a b p q r s
    have L:=spatial_fixed_temporal_difference t h a b p q r s
    change W p q*W r s-B p q r s^2=c*(p*s-q*r)^2 at A
    change W (r-p) (s-q)=W p q+W r s-2*B p q r s at L
    have Z:=mul_nonneg C.le (W0 (r-p) (s-q))
    have R:=mul_nonneg C.le (sq_nonneg (p*s-q*r))
    nlinarith only [A,congrArg (fun v=>c*v) L,Z,R]
  have U:c+B p q r s≤sqrt (c+W p q)*sqrt (c+W r s):=by
    apply (le_abs_self _).trans
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))).mp
    rw [sq_abs,mul_pow,sq_sqrt E.le,sq_sqrt F.le]
    exact G
  have V:B p q (r-p) (s-q)=B p q r s-W p q:=by
    unfold B W spatialFixedTemporalBilinear spatialFixedTemporalQuadratic K minor
    ring
  rw [spatial_fixed_temporal_det_split,spatial_fixed_temporal_det_split]
  change sqrt (c+W p q)+B p q (r-p) (s-q)/sqrt (c+W p q)≤sqrt (c+W r s)
  have R:0<sqrt (c+W p q):=sqrt_pos.mpr E
  have L:sqrt (c+W p q)+B p q (r-p) (s-q)/sqrt (c+W p q)=(c+B p q r s)/sqrt (c+W p q):=by
    rw [V]
    field_simp [R.ne']
    nlinarith only [sq_sqrt E.le]
  rw [L]
  exact (div_le_iff₀ R).mpr (by rw [mul_comm];exact U)

#print axioms spatial_fixed_temporal_gram_identity
end AdS4CFT3.DiskQES.Covariant
