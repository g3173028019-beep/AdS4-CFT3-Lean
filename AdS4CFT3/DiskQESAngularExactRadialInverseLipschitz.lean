import AdS4CFT3.DiskQESAngularRadialAffineActualSlope
import Mathlib.Analysis.Calculus.MeanValue

/-!
# True nonlinear radial inverse current Lipschitz on a subcritical ball
The exact radial slope derivative with respect to the
prescribed current J is 1/[p(1−t²J²/p)^(3/2)]. On the
genuine small-current ball |J|≤(1/2)sqrt(1−t), the physical
gap is at least 3/4 and this derivative is bounded by 2/p.
This yields a true fixed-depth Lipschitz estimate without
inventing uniform coercivity of the full weak area.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem exact_radial_current_gap_half_ball {t J : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (A : |J|≤(1/2)*sqrt (1-t)):
    3/4≤exactRadialCurrentGap t J := by
  have P:0<radialWeight t:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
  have M:0≤(1/2:ℝ)*sqrt (1-t):=by positivity
  have K:|J|^2≤((1/2:ℝ)*sqrt (1-t))^2:=(sq_le_sq₀ (abs_nonneg _) M).mpr A
  rw [sq_abs,mul_pow,sq_sqrt (sub_nonneg.mpr T.2.le)] at K
  have Q:radialWeight t*t^2=(1-t)*(1+t):=by
    unfold radialWeight ang
    field_simp [T.1.ne'] <;>ring
  have E:J^2/radialWeight t≤(1/4)*t^2:=by
    apply (div_le_iff₀ P).mpr
    have E0:(1/4:ℝ)*(1-t)≤(1/4)*((1-t)*(1+t)):=by
      nlinarith only [mul_nonneg (sub_nonneg.mpr T.2.le) T.1.le]
    rw [show (1/4:ℝ)*t^2*radialWeight t=(1/4)*(radialWeight t*t^2) by ring,Q]
    exact (by nlinarith only [K] : J^2≤(1/4)*(1-t)).trans E0
  have U:t^4≤1:=pow_le_one₀ T.1.le T.2.le
  have V:=mul_le_mul_of_nonneg_left E (sq_nonneg t)
  unfold exactRadialCurrentGap
  rw [mul_div_assoc]
  nlinarith only [V,U]

theorem exact_radial_inverse_current_derivative {t J : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (G : 0<exactRadialCurrentGap t J):
    HasDerivAt (exactRadialInverseSlope t)
      (1/(radialWeight t*exactRadialCurrentGap t J*sqrt (exactRadialCurrentGap t J))) J := by
  let p:=radialWeight t
  let d:=exactRadialCurrentGap t J
  have P:0<p:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
  have D0:0<d:=G
  have D:HasDerivAt (exactRadialCurrentGap t) (-2*t^2*J/p) J:=by
    unfold exactRadialCurrentGap
    convert ((((hasDerivAt_id' J).fun_pow 2).const_mul (t^2)).div_const p).const_sub 1 using 1
    norm_num
    ring
  have L:HasDerivAt (fun j=>p*sqrt (exactRadialCurrentGap t j))
      (p*((-2*t^2*J/p)/(2*sqrt d))) J:=(D.sqrt G.ne').const_mul p
  have M:= (hasDerivAt_id' J).div L (mul_pos P (sqrt_pos.mpr D0)).ne'
  unfold exactRadialInverseSlope
  apply M.congr_deriv
  change (1*(p*sqrt d)-J*(p*((-2*t^2*J/p)/(2*sqrt d))))/(p*sqrt d)^2=
    1/(p*d*sqrt d)
  have K:p*d=p-t^2*J^2:=by
    change p*(1-t^2*J^2/p)=p-t^2*J^2
    field_simp [P.ne'] <;>ring
  field_simp [P.ne',D0.ne',(sqrt_pos.mpr D0).ne']
  rw [sq_sqrt D0.le]
  linear_combination d*K

theorem exact_radial_inverse_half_ball_derivative_bound {t J : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (A : |J|≤(1/2)*sqrt (1-t)):
    ‖deriv (exactRadialInverseSlope t) J‖≤2/radialWeight t := by
  have G:=exact_radial_current_gap_half_ball T A
  have D:0<exactRadialCurrentGap t J:=(by norm_num : (0:ℝ)<3/4).trans_le G
  have P:0<radialWeight t:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
  have R:3/4≤sqrt (exactRadialCurrentGap t J):=by
    apply (sq_le_sq₀ (by norm_num : 0≤(3/4:ℝ)) (sqrt_nonneg _)).mp
    rw [sq_sqrt D.le]
    linarith only [G]
  have H:1/2≤exactRadialCurrentGap t J*sqrt (exactRadialCurrentGap t J):=by
    have B:=mul_le_mul G R (by norm_num : 0≤(3/4:ℝ)) D.le
    linarith only [B]
  rw [(exact_radial_inverse_current_derivative T D).deriv,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have E:radialWeight t*(1/2)≤radialWeight t*exactRadialCurrentGap t J*sqrt (exactRadialCurrentGap t J):=by
    nlinarith only [mul_le_mul_of_nonneg_left H P.le]
  exact (div_le_div_of_nonneg_left zero_le_one (by positivity : 0<radialWeight t*(1/2)) E).trans_eq (by
    field_simp [P.ne'] <;>ring)

theorem exact_radial_inverse_half_ball_lipschitz {t J K : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (A : |J|≤(1/2)*sqrt (1-t)) (B : |K|≤(1/2)*sqrt (1-t)):
    |exactRadialInverseSlope t J-exactRadialInverseSlope t K|≤(2/radialWeight t)*|J-K| := by
  let M:ℝ:=(1/2)*sqrt (1-t)
  have P:J∈Icc (-M) M:=abs_le.mp A
  have Q:K∈Icc (-M) M:=abs_le.mp B
  have R:=Convex.norm_image_sub_le_of_norm_deriv_le (f:=exactRadialInverseSlope t)
    (fun j X=>(exact_radial_inverse_current_derivative T ((by norm_num : (0:ℝ)<3/4).trans_le
      (exact_radial_current_gap_half_ball T (abs_le.mpr X)))).differentiableAt)
    (fun j X=>exact_radial_inverse_half_ball_derivative_bound T (abs_le.mpr X))
    (convex_Icc (-M) M) Q P
  simpa only [Real.norm_eq_abs] using R

#print axioms exact_radial_inverse_current_derivative
#print axioms exact_radial_inverse_half_ball_lipschitz
end AdS4CFT3.DiskQES.Angular
