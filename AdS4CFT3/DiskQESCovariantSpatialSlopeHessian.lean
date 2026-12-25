import AdS4CFT3.DiskQESCovariantSpatialSlopeConvexity

/-! # Exact spatial slope Hessian and strict ellipticity in the subcritical sector

For fixed logarithmic height and temporal slopes, the true
spatial-slope second directional derivative is
c[W(δp,δq)+(p δq−q δp)²]/D^(3/2). Thus it is
strictly positive for every nonzero spatial slope variation
when c=1−α K_time>0. This quantitative Hessian uses the
genuine full temporal/spatial mixed-minor dependence, not
the purely static Hessian. It does not treat the height
direction, whose redshift changes along a normal deformation.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open AnnularRT AnnularHRT

def spatialFixedTemporalSlopeLine (t h a b p q r s l : ℝ):ℝ:=
  sqrt (determinant t h (p+l*r) (q+l*s) a b)

theorem spatial_fixed_temporal_line_det (t h a b p q r s l : ℝ):
    determinant t h (p+l*r) (q+l*s) a b=
    determinant t h p q a b+2*l*spatialFixedTemporalBilinear t h a b p q r s+
      l^2*spatialFixedTemporalQuadratic t h a b r s := by
  unfold determinant spatialFixedTemporalBilinear spatialFixedTemporalQuadratic K minor
  ring

theorem spatial_fixed_temporal_bilinear_line (t h a b p q r s l : ℝ):
    spatialFixedTemporalBilinear t h a b (p+l*r) (q+l*s) r s=
      spatialFixedTemporalBilinear t h a b p q r s+l*spatialFixedTemporalQuadratic t h a b r s := by
  unfold spatialFixedTemporalBilinear spatialFixedTemporalQuadratic K minor;ring

theorem spatial_fixed_temporal_line_det_pos {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (h a b p q r s l : ℝ) (C : 0<spatialTemporalGap t h a b):
    0<determinant t h (p+l*r) (q+l*s) a b := by
  rw [spatial_fixed_temporal_det_split]
  exact add_pos_of_pos_of_nonneg C ((mul_nonneg C.le (K_nonneg T _ _)).trans
    (spatial_fixed_temporal_quadratic_lower T h a b _ _))

theorem spatial_fixed_temporal_line_det_derivative (t h a b p q r s l : ℝ):
    HasDerivAt (fun z=>determinant t h (p+z*r) (q+z*s) a b)
      (2*spatialFixedTemporalBilinear t h a b (p+l*r) (q+l*s) r s) l := by
  simp_rw [spatial_fixed_temporal_line_det,spatial_fixed_temporal_bilinear_line]
  have E:HasDerivAt (fun z:ℝ=>z^2) (2*l) l:=by
    simpa using (hasDerivAt_id' l).fun_pow 2
  convert ((((hasDerivAt_id' l).const_mul 2).mul_const (spatialFixedTemporalBilinear t h a b p q r s)).const_add
      (determinant t h p q a b)).fun_add (E.mul_const (spatialFixedTemporalQuadratic t h a b r s)) using 1
  ring

theorem spatial_fixed_temporal_slope_line_first {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (h a b p q r s l : ℝ) (C : 0<spatialTemporalGap t h a b):
    HasDerivAt (spatialFixedTemporalSlopeLine t h a b p q r s)
      (spatialFixedTemporalBilinear t h a b (p+l*r) (q+l*s) r s/
        sqrt (determinant t h (p+l*r) (q+l*s) a b)) l := by
  have D:=spatial_fixed_temporal_line_det_pos T h a b p q r s l C
  unfold spatialFixedTemporalSlopeLine
  convert (spatial_fixed_temporal_line_det_derivative t h a b p q r s l).sqrt D.ne' using 1
  field_simp [(sqrt_pos.mpr D).ne']

theorem spatial_fixed_temporal_slope_line_second {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (h a b p q r s l : ℝ) (C : 0<spatialTemporalGap t h a b):
    HasDerivAt (deriv (spatialFixedTemporalSlopeLine t h a b p q r s))
      ((spatialTemporalGap t h a b)*
        (spatialFixedTemporalQuadratic t h a b r s+(p*s-q*r)^2)/
      (sqrt (determinant t h (p+l*r) (q+l*s) a b))^3) l := by
  let D:=determinant t h (p+l*r) (q+l*s) a b
  let B:=spatialFixedTemporalBilinear t h a b (p+l*r) (q+l*s) r s
  let W:=spatialFixedTemporalQuadratic t h a b r s
  let c:=spatialTemporalGap t h a b
  have D0:0<D:=spatial_fixed_temporal_line_det_pos T h a b p q r s l C
  have Dn:sqrt D≠0:=(sqrt_pos.mpr D0).ne'
  have E:deriv (spatialFixedTemporalSlopeLine t h a b p q r s)=
    (fun z=>spatialFixedTemporalBilinear t h a b (p+z*r) (q+z*s) r s/
      sqrt (determinant t h (p+z*r) (q+z*s) a b)):=funext fun z=>
      (spatial_fixed_temporal_slope_line_first T h a b p q r s z C).deriv
  rw [E]
  have Bd:HasDerivAt (fun z=>spatialFixedTemporalBilinear t h a b (p+z*r) (q+z*s) r s) W l:=by
    simp_rw [spatial_fixed_temporal_bilinear_line]
    simpa only [one_mul] using ((hasDerivAt_id' l).mul_const W).const_add (spatialFixedTemporalBilinear t h a b p q r s)
  have A:=Bd.fun_div (spatial_fixed_temporal_slope_line_first T h a b p q r s l C) Dn
  change HasDerivAt (fun z=>spatialFixedTemporalBilinear t h a b (p+z*r) (q+z*s) r s/
    sqrt (determinant t h (p+z*r) (q+z*s) a b)) ((W*sqrt D-B*(B/sqrt D))/(sqrt D)^2) l at A
  have G:=spatial_fixed_temporal_gram_identity T h a b (p+l*r) (q+l*s) r s
  have J:spatialFixedTemporalQuadratic t h a b (p+l*r) (q+l*s)=D-c:=by
    unfold D;rw [spatial_fixed_temporal_det_split];unfold c;ring
  rw [J] at G
  change (D-c)*W-B^2=c*((p+l*r)*s-(q+l*s)*r)^2 at G
  have E0:(p+l*r)*s-(q+l*s)*r=p*s-q*r:=by ring
  rw [E0] at G
  convert A using 1
  change c*(W+(p*s-q*r)^2)/(sqrt D)^3=(W*sqrt D-B*(B/sqrt D))/(sqrt D)^2
  field_simp [Dn]
  rw [sq_sqrt D0.le]; nlinarith only [G]

theorem actual_regular_spatial_slope_strict_hessian {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (h a b p q r s l : ℝ) (C : 0<spatialTemporalGap t h a b) (V : r≠0 ∨ s≠0):
    0<deriv (deriv (spatialFixedTemporalSlopeLine t h a b p q r s)) l := by
  rw [(spatial_fixed_temporal_slope_line_second T h a b p q r s l C).deriv]
  exact div_pos (mul_pos C (add_pos_of_pos_of_nonneg
    (spatial_fixed_temporal_quadratic_pos T h a b r s C V) (sq_nonneg _)))
    (pow_pos (sqrt_pos.mpr (spatial_fixed_temporal_line_det_pos T h a b p q r s l C)) 3)

#print axioms actual_regular_spatial_slope_strict_hessian
end AdS4CFT3.DiskQES.Covariant
