import AdS4CFT3.DiskQESAngularCriticalRadialDualOptimum

/-!
# True inverse weighted gradient pole at the constant-source critical amplitude

At exactly (εM)^2 C=1 the actual radial saturation
gap vanishes at the unique interior peak a. Its exact
factorization is C(1+t)gap=(t−a)^2 P(t), with P
strictly positive on the physical interval. Hence
for t near a, gap is positive and at most a fixed
multiple of (t−a)^2, and the inverse weighted radial
gradient squared is bounded below by a positive
multiple of (t−a)^(-2). This is an actual physical
energy divergence, not merely one saturated point.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

def constantRadialPeakPolynomial (t : ℝ):ℝ:=
  t^3+(2*constantRadialPeakDepth-1)*t^2+
    (3*constantRadialPeakDepth^2-2*constantRadialPeakDepth)*t+
      (4*constantRadialPeakDepth^3-3*constantRadialPeakDepth^2)

theorem constant_radial_peak_polynomial_positive {t : ℝ} (T : t∈Icc (0:ℝ) 1):
    0<constantRadialPeakPolynomial t := by
  let a:=constantRadialPeakDepth
  have A:(3:ℝ)/4<a:=constant_radial_peak_depth_bounds.1
  have P:0<a:=by linarith only [A]
  have B:0≤2*a-1:=by linarith only [A]
  have C:0≤3*a^2-2*a:=by nlinarith only [mul_nonneg P.le (show 0≤3*a-2 by linarith only [A])]
  have D:0<4*a^3-3*a^2:=by nlinarith only [mul_pos (sq_pos_of_pos P) (show 0<4*a-3 by linarith only [A])]
  unfold constantRadialPeakPolynomial
  exact add_pos_of_nonneg_of_pos (add_nonneg (add_nonneg (pow_nonneg T.1 3)
      (mul_nonneg B (sq_nonneg t))) (mul_nonneg C T.1)) D

theorem constant_radial_peak_polynomial_upper {t : ℝ} (T : t∈Icc (0:ℝ) 1):
    constantRadialPeakPolynomial t≤10 := by
  let a:=constantRadialPeakDepth
  have A:0<a:=by linarith only [constant_radial_peak_depth_bounds.1]
  have B:a≤1:=constant_radial_peak_depth_bounds.2.le
  have B2:a^2≤1:=pow_le_one₀ A.le B
  have B3:a^3≤1:=pow_le_one₀ A.le B
  have T2:t^2≤1:=pow_le_one₀ T.1 T.2
  have T3:t^3≤1:=pow_le_one₀ T.1 T.2
  have W:(2*a-1)*t^2≤2:=by
    have K:=mul_le_mul_of_nonneg_right (show 2*a-1≤2 by linarith only [B]) (sq_nonneg t)
    nlinarith only [K,T2]
  have Z:(3*a^2-2*a)*t≤3:=by
    have K:=mul_le_mul_of_nonneg_right (show 3*a^2-2*a≤3 by linarith only [B2,A]) T.1
    linarith only [K,T.2]
  have X:4*a^3-3*a^2≤4:=by linarith only [B3,sq_nonneg a]
  unfold constantRadialPeakPolynomial
  change t^3+(2*a-1)*t^2+(3*a^2-2*a)*t+(4*a^3-3*a^2)≤10
  linarith only [T3,W,Z,X]

theorem critical_constant_radial_gap_factor {eps M : ℝ}
    (A : (eps*M)^2*constantRadialPeakCapacity=1) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    constantRadialPeakCapacity*(1+t)*exactRadialCurrentGap t
      (radialAffineStateCurrent eps (fun _=>M) t)=
      (t-constantRadialPeakDepth)^2*constantRadialPeakPolynomial t := by
  rw [constant_radial_gap_exact eps M T]
  have C:0<constantRadialPeakCapacity:=constant_radial_peak_capacity_pos
  have W:(eps*M)^2=1/constantRadialPeakCapacity:=(eq_div_iff C.ne').mpr A
  rw [W]
  have B:0<1+t:=by linarith only [T.1]
  unfold constantRadialSaturationShape constantRadialPeakPolynomial
  calc
    _=constantRadialPeakCapacity*(1+t)-t^4*(1-t):=by
      field_simp [C.ne',B.ne'] <;> ring
    _=_:=constant_radial_peak_factorization t

theorem critical_constant_radial_gap_positive_off_peak {eps M : ℝ}
    (A : (eps*M)^2*constantRadialPeakCapacity=1) {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (N : t≠constantRadialPeakDepth):
    0<exactRadialCurrentGap t (radialAffineStateCurrent eps (fun _=>M) t) := by
  have B:0<constantRadialPeakCapacity*(1+t):=mul_pos constant_radial_peak_capacity_pos (by linarith only [T.1])
  apply pos_of_mul_pos_left _ B.le
  rw [mul_comm,critical_constant_radial_gap_factor A T]
  exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr N)) (constant_radial_peak_polynomial_positive (Ioo_subset_Icc_self T))

theorem critical_constant_radial_gap_quadratic_upper {eps M : ℝ}
    (A : (eps*M)^2*constantRadialPeakCapacity=1) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    exactRadialCurrentGap t (radialAffineStateCurrent eps (fun _=>M) t)≤
      (10/constantRadialPeakCapacity)*(t-constantRadialPeakDepth)^2 := by
  let c:=constantRadialPeakCapacity
  let a:=constantRadialPeakDepth
  let g:=exactRadialCurrentGap t (radialAffineStateCurrent eps (fun _=>M) t)
  have C:0<c:=constant_radial_peak_capacity_pos
  have G:0≤g:=actual_constant_radial_critical_gap_nonneg A.le T
  have W:c*g≤c*(1+t)*g:=by
    nlinarith only [mul_nonneg (mul_nonneg C.le T.1.le) G]
  have B:=mul_le_mul_of_nonneg_left (constant_radial_peak_polynomial_upper (Ioo_subset_Icc_self T))
    (sq_nonneg (t-a))
  have F:=critical_constant_radial_gap_factor A T
  change c*(1+t)*g=(t-a)^2*constantRadialPeakPolynomial t at F
  have K:c*g≤10*(t-a)^2:=by nlinarith only [W,B,F]
  change g≤10/c*(t-a)^2
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ C).mpr (by nlinarith only [K])

def criticalRadialPoleWidth:ℝ:=
  min ((1-constantRadialPeakDepth)/2) (constantRadialPeakCapacity/(40*(1+constantRadialPeakCapacity)))

theorem critical_radial_pole_width_pos:0<criticalRadialPoleWidth:=by
  unfold criticalRadialPoleWidth
  exact lt_min (by linarith only [constant_radial_peak_depth_bounds.2])
    (div_pos constant_radial_peak_capacity_pos (by linarith only [constant_radial_peak_capacity_pos]))

theorem critical_radial_pole_strip {t : ℝ}
    (T : t∈Ioo constantRadialPeakDepth (constantRadialPeakDepth+criticalRadialPoleWidth)):
    t∈Ioo (0:ℝ) 1 := by
  have R:criticalRadialPoleWidth≤(1-constantRadialPeakDepth)/2:=min_le_left _ _
  exact ⟨by linarith only [T.1,constant_radial_peak_depth_bounds.1],
    by linarith only [T.2,R,constant_radial_peak_depth_bounds.2]⟩

theorem critical_radial_gap_small_on_strip {eps M : ℝ}
    (A : (eps*M)^2*constantRadialPeakCapacity=1) {t : ℝ}
    (T : t∈Ioo constantRadialPeakDepth (constantRadialPeakDepth+criticalRadialPoleWidth)):
    exactRadialCurrentGap t (radialAffineStateCurrent eps (fun _=>M) t)≤1/2 := by
  let a:=constantRadialPeakDepth
  let c:=constantRadialPeakCapacity
  have C:0<c:=constant_radial_peak_capacity_pos
  have X:=critical_radial_pole_strip T
  have B:0<t-a:=sub_pos.mpr T.1
  have D:t-a≤1:=by linarith only [X.2,constant_radial_peak_depth_bounds.1]
  have L:t-a≤c/(40*(1+c)):=by
    have R:criticalRadialPoleWidth≤c/(40*(1+c)):=min_le_right _ _
    linarith only [T.2,R]
  have K:t-a≤c/40:=L.trans (div_le_div_of_nonneg_left C.le (by norm_num) (by linarith only [C]))
  have Q:(t-a)^2≤t-a:=by nlinarith only [mul_nonneg B.le (sub_nonneg.mpr D)]
  have W:10/c*(t-a)^2≤1/2:=by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ C).mpr (by linarith only [K,Q,C])
  exact (critical_constant_radial_gap_quadratic_upper A X).trans W

def actualRadialInverseWeighted (eps : ℝ) (F : ℝ→ℝ) (t : ℝ):ℝ:=
  radialAffineStateCurrent eps F t/sqrt (radialWeight t)/
    sqrt (exactRadialCurrentGap t (radialAffineStateCurrent eps F t))

theorem actual_radial_inverse_weighted_square {eps : ℝ} {F : ℝ→ℝ}
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (G : 0<exactRadialCurrentGap t (radialAffineStateCurrent eps F t)):
    (actualRadialInverseWeighted eps F t)^2=
      radialActualSaturation eps F t/(t^2*exactRadialCurrentGap t (radialAffineStateCurrent eps F t)) := by
  have P:0<radialWeight t:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
  unfold actualRadialInverseWeighted radialActualSaturation
  rw [div_pow,div_pow,sq_sqrt P.le,sq_sqrt G.le]
  field_simp [P.ne',G.ne',T.1.ne']

theorem actual_critical_radial_inverse_weighted_pole {eps M : ℝ}
    (A : (eps*M)^2*constantRadialPeakCapacity=1) {t : ℝ}
    (T : t∈Ioo constantRadialPeakDepth (constantRadialPeakDepth+criticalRadialPoleWidth)):
    (constantRadialPeakCapacity/20)/(t-constantRadialPeakDepth)^2≤
      (actualRadialInverseWeighted eps (fun _=>M) t)^2 := by
  let a:=constantRadialPeakDepth
  let c:=constantRadialPeakCapacity
  let g:=exactRadialCurrentGap t (radialAffineStateCurrent eps (fun _=>M) t)
  have X:=critical_radial_pole_strip T
  have C:0<c:=constant_radial_peak_capacity_pos
  have N:t≠a:=ne_of_gt T.1
  have G:0<g:=critical_constant_radial_gap_positive_off_peak A X N
  have B:g≤10/c*(t-a)^2:=critical_constant_radial_gap_quadratic_upper A X
  have U:g≤1/2:=critical_radial_gap_small_on_strip A T
  have S:1/2≤radialActualSaturation eps (fun _=>M) t:=by
    change 1-radialActualSaturation eps (fun _=>M) t≤1/2 at U
    linarith only [U]
  rw [actual_radial_inverse_weighted_square X G]
  change (c/20)/(t-a)^2≤radialActualSaturation eps (fun _=>M) t/(t^2*g)
  have D:t^2*g≤(10/c)*(t-a)^2:=by
    have V:t^2≤1:=pow_le_one₀ X.1.le X.2.le
    exact (by simpa using mul_le_mul_of_nonneg_right V G.le : t^2*g≤g).trans B
  have Y:0<t^2*g:=mul_pos (sq_pos_of_pos X.1) G
  apply (div_le_div_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr N)) Y).mpr
  have K:=mul_le_mul_of_nonneg_left D (show 0≤c/20 by positivity)
  have X0:(c/20)*(10/c*(t-a)^2)=(1/2)*(t-a)^2:=by field_simp [C.ne'];ring
  rw [X0] at K
  exact K.trans (mul_le_mul_of_nonneg_right S (sq_nonneg _))

#print axioms critical_constant_radial_gap_factor
#print axioms actual_critical_radial_inverse_weighted_pole
end AdS4CFT3.DiskQES.Angular
