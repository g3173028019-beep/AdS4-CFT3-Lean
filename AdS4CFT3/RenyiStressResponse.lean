import AdS4CFT3.SpinCorrelator
import AdS4CFT3.RenyiHolography
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-! # Spherical modular response from the actual separated stress two-point tensor
At opposite Euclidean thermal times contact terms cannot contribute. We
use Perlmutter's replica-thermal Ward interface, arXiv:1308.1083 §2,
and independently compute its H²-normalized geometric coefficient. -/
noncomputable section
namespace AdS4CFT3.Renyi.Response
open AdS4CFT3.CFT.Spin Real MeasureTheory Filter Set
open scoped Topology
def timeMap(u τ:ℝ):=sin τ/(cosh u+cos τ)
def radiusMap(u τ:ℝ):=sinh u/(cosh u+cos τ)
def conformal(u τ:ℝ):=(cosh u+cos τ)⁻¹
def weight(u τ:ℝ):=conformal u τ*(deriv (timeMap u) τ)^2
lemma timeD (u τ:ℝ)(h:cosh u+cos τ≠0):HasDerivAt (timeMap u)
    ((cos τ*(cosh u+cos τ)+sin τ^2)/(cosh u+cos τ)^2) τ:=by
  apply ((hasDerivAt_sin τ).fun_div ((hasDerivAt_cos τ).const_add (cosh u)) h).congr_deriv;ring
lemma radialD (u τ:ℝ)(h:cosh u+cos τ≠0):HasDerivAt (radiusMap u) (sinh u*sin τ/(cosh u+cos τ)^2) τ:=by
  apply ((hasDerivAt_const τ (sinh u)).fun_div ((hasDerivAt_cos τ).const_add (cosh u)) h).congr_deriv;ring
lemma geom {u:ℝ}(hu:0<u):
    weight 0 0=1/8 ∧ weight u π=1/(cosh u-1)^3 ∧ deriv (radiusMap u) π=0:=by
  have hc:0<cosh u-1:=sub_pos.mpr (one_lt_cosh.mpr hu.ne')
  have hd:cosh u+cos π≠0:=by simpa [sub_eq_add_neg] using hc.ne'
  constructor
  · rw [weight,(timeD 0 0 (by norm_num)).deriv];norm_num [conformal]
  · rw [weight,(timeD u π hd).deriv,(radialD u π hd).deriv]
    simp only [conformal,cos_pi,sin_pi,zero_pow (by decide:2≠0),mul_zero,zero_div,add_zero,neg_one_mul,←sub_eq_add_neg]
    constructor
    · change (cosh u-1)⁻¹*((-(cosh u-1))/(cosh u-1)^2)^2=1/(cosh u-1)^3
      field_simp [hc.ne'] <;> ring
    · trivial
def ray(r:ℝ):X:=![0,r,0]
lemma flat {r:ℝ}(hr:0<r):tensorTwo 3 (ray r) 0 0 0 0=(2:ℝ)/(3*r^6):=by
  have hs:sqr (ray r)=r^2:=by simp [sqr,dot,ray,Fin.sum_univ_three,sq]
  rw [tensorTwo,hs,Real.rpow_neg (sq_nonneg _),show (r^2)^(3:ℝ)=(r^2)^3 by norm_num]
  norm_num [shape,reflection,δ,ray];ring
def opposite(C u:ℝ):=C*weight 0 0*weight u π*tensorTwo 3 (ray (radiusMap u π)) 0 0 0 0
lemma kernel {u:ℝ}(hu:0<u)(C:ℝ):opposite C u=C/(12*(cosh u+1)^3):=by
  have hc:0<cosh u-1:=sub_pos.mpr (one_lt_cosh.mpr hu.ne')
  have hp:0<cosh u+1:=by positivity
  have hs:0<sinh u:=sinh_pos_iff.mpr hu
  have hg:=geom hu
  have hr:radiusMap u π=sinh u/(cosh u-1):=by simp [radiusMap,sub_eq_add_neg]
  have hsq:(sinh u/(cosh u-1))^2=(cosh u+1)/(cosh u-1):=by
    rw [div_pow];field_simp [hc.ne'];nlinarith only [cosh_sq_sub_sinh_sq u]
  have h6:(sinh u/(cosh u-1))^6=((cosh u+1)/(cosh u-1))^3:=by rw [←hsq];ring
  unfold opposite;rw [hg.1,hg.2.1,hr,flat (div_pos hs hc),h6];field_simp [hc.ne',hp.ne'] <;> ring
def Hcov(C:ℝ):=2*π*(∫u:ℝ in Ioi (0:ℝ),sinh u*opposite C u)
lemma radial_integral:(∫u:ℝ in Ioi (0:ℝ),sinh u/(cosh u+1)^3)=1/8:=by
  let g(u:ℝ):= -1/(2*(cosh u+1)^2)
  have d(u:ℝ):HasDerivAt g (sinh u/(cosh u+1)^3) u:=by
    apply ((hasDerivAt_const u (-1:ℝ)).fun_div ((((hasDerivAt_cosh u).add_const 1).fun_pow 2).const_mul 2) (by positivity)).congr_deriv
    field_simp [show cosh u+1≠0 by positivity] <;> ring
  have hi:Tendsto g atTop (𝓝 0):=by
    have h:Tendsto (fun u:ℝ=>cosh u+1) atTop atTop:=by
      apply tendsto_atTop_mono _ (tendsto_exp_atTop.atTop_mul_const (by norm_num:0<(1:ℝ)/2))
      intro u;rw [cosh_eq];linarith [exp_pos (-u)]
    have h2:Tendsto (fun u:ℝ=>(cosh u+1)^2) atTop atTop:=(tendsto_pow_atTop (by decide:2≠0)).comp h
    exact tendsto_const_nhds.div_atTop (h2.const_mul_atTop (by norm_num:0<(2:ℝ)))
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (a:=0) (fun u _=>d u) (fun u hu=>div_nonneg (sinh_nonneg_iff.mpr hu.le) (by positivity)) hi]
  norm_num [g]
theorem hyperbolic_covariance (C:ℝ):Hcov C=π*C/48:=by
  have he:∫u:ℝ in Ioi (0:ℝ),sinh u*opposite C u=∫u:ℝ in Ioi (0:ℝ),(C/12)*(sinh u/(cosh u+1)^3):=by
    apply setIntegral_congr_fun measurableSet_Ioi;intro u hu;dsimp only;rw [kernel hu];field_simp [show cosh u+1≠0 by positivity] <;> ring
  unfold Hcov;rw [he,integral_const_mul,radial_integral];ring
def wardSlope(C U:ℝ):= -2*π^2*Harea U*Hcov C
theorem universal_slope (C:ℝ):Tendsto (wardSlope C) atTop (𝓝 (π^4*C/12)):=by
  have h:=(Harea_limit.const_mul (-2*π^2)).mul_const (Hcov C)
  rw [hyperbolic_covariance] at h
  convert h using 2 <;> first | rfl | (unfold wardSlope;rw [hyperbolic_covariance]) | ring
end AdS4CFT3.Renyi.Response
