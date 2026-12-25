import AdS4CFT3.RenyiStressResponse
import AdS4CFT3.CurrentPosition
/-! # R-charge susceptibility from the separated spin-one correlator
Opposite thermal times reverse the orientation of the second time index.
This sign is absent in the spin-two calculation. -/
noncomputable section
namespace AdS4CFT3.Renyi.Response
open AdS4CFT3.CFT.Spin Real MeasureTheory Filter Set
open scoped Topology
def Jweight(u τ:ℝ):=conformal u τ*deriv (timeMap u) τ
lemma Jweights {u:ℝ}(hu:0<u):Jweight 0 0=1/4 ∧ Jweight u π= -1/(cosh u-1)^2:=by
  have hc:0<cosh u-1:=sub_pos.mpr (one_lt_cosh.mpr hu.ne')
  have hd:cosh u+cos π≠0:=by simpa [sub_eq_add_neg] using hc.ne'
  constructor
  · rw [Jweight,(timeD 0 0 (by norm_num)).deriv];norm_num [conformal]
  · rw [Jweight,(timeD u π hd).deriv];simp only [conformal,cos_pi,sin_pi,zero_pow (by decide:2≠0),add_zero,neg_one_mul,←sub_eq_add_neg]
    field_simp [hc.ne'] <;> ring
lemma flatJ(r:ℝ):vectorTwo 2 (ray r) 0 0=1/r^4:=by
  have hs:sqr (ray r)=r^2:=by simp [sqr,dot,ray,Fin.sum_univ_three,sq]
  rw [vectorTwo,hs,Real.rpow_neg (sq_nonneg _),show (r^2)^(2:ℝ)=(r^2)^2 by norm_num]
  norm_num [reflection,δ,ray];ring
def oppositeJ(C u:ℝ):=C*Jweight 0 0*Jweight u π*vectorTwo 2 (ray (radiusMap u π)) 0 0
lemma kernelJ {u:ℝ}(hu:0<u)(C:ℝ):oppositeJ C u= -C/(4*(cosh u+1)^2):=by
  have hc:0<cosh u-1:=sub_pos.mpr (one_lt_cosh.mpr hu.ne')
  have hp:0<cosh u+1:=by positivity
  have hr:radiusMap u π=sinh u/(cosh u-1):=by simp [radiusMap,sub_eq_add_neg]
  have hsq:(sinh u/(cosh u-1))^2=(cosh u+1)/(cosh u-1):=by
    rw [div_pow];field_simp [hc.ne'];nlinarith only [cosh_sq_sub_sinh_sq u]
  have h4:(sinh u/(cosh u-1))^4=((cosh u+1)/(cosh u-1))^2:=by rw [←hsq];ring
  rw [oppositeJ,(Jweights hu).1,(Jweights hu).2,hr,flatJ,h4];field_simp [hc.ne',hp.ne'] <;> ring
def HcovJ(C:ℝ):=2*π*(∫u:ℝ in Ioi (0:ℝ),sinh u*oppositeJ C u)
lemma radial_integralJ:(∫u:ℝ in Ioi (0:ℝ),sinh u/(cosh u+1)^2)=1/2:=by
  let g(u:ℝ):= -1/(cosh u+1)
  have d(u:ℝ):HasDerivAt g (sinh u/(cosh u+1)^2) u:=by
    apply ((hasDerivAt_const u (-1:ℝ)).fun_div ((hasDerivAt_cosh u).add_const 1) (by positivity)).congr_deriv;ring
  have h:Tendsto (fun u:ℝ=>cosh u+1) atTop atTop:=by
    apply tendsto_atTop_mono _ (tendsto_exp_atTop.atTop_mul_const (by norm_num:0<(1:ℝ)/2));intro u;rw [cosh_eq];linarith [exp_pos (-u)]
  have hi:Tendsto g atTop (𝓝 0):=tendsto_const_nhds.div_atTop h
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (a:=0) (fun u _=>d u) (fun u hu=>div_nonneg (sinh_nonneg_iff.mpr hu.le) (sq_nonneg _)) hi]
  norm_num [g]
theorem hyperbolic_current(C:ℝ):HcovJ C= -π*C/4:=by
  have he:∫u:ℝ in Ioi (0:ℝ),sinh u*oppositeJ C u=∫u:ℝ in Ioi (0:ℝ),(-C/4)*(sinh u/(cosh u+1)^2):=by
    apply setIntegral_congr_fun measurableSet_Ioi;intro u hu;dsimp only;rw [kernelJ hu];field_simp [show cosh u+1≠0 by positivity] <;> ring
  unfold HcovJ;rw [he,integral_const_mul,radial_integralJ];ring
def sourceWard(C U:ℝ):= -(2*π)^2*Harea U*HcovJ C
theorem current_susceptibility(C:ℝ):Tendsto (sourceWard C) atTop (𝓝 (-2*π^4*C)):=by
  have h:=(Harea_limit.const_mul (-(2*π)^2)).mul_const (HcovJ C)
  rw [hyperbolic_current] at h
  convert h using 2 <;> first | rfl | (unfold sourceWard;rw [hyperbolic_current]) | ring
end AdS4CFT3.Renyi.Response
