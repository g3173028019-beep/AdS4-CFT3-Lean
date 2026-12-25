import AdS4CFT3.PlanarVolterraKernel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! # Complex-frequency analytic continuation: an integrable tortoise-lag bound
t=1-r(1-v) magnifies an arbitrarily thin horizon layer. The dangerous absolute
phase is replaced by a propagation lag; one fixed integrable r^{-1/2}
envelope controls *every normalized Taylor coefficient*, including v→1. -/
noncomputable section
namespace AdS4CFT3.Planar.ComplexMode
open Real Complex Filter Set MeasureTheory DC
open scoped Topology
def slope(a:ℝ):=min 1 (3-a)
def radius(a:ℝ):=slope a/4
def ray(v r:ℝ):=1-r*(1-v)
def ext(a v:ℝ):=if v∈Ico (0:ℝ) 1 then depth a v else 0
def lag(a v r:ℝ):=if v∈Ico (0:ℝ) 1 ∧ r∈Ioc (0:ℝ) 1 then ext a (ray v r)-ext a v else 0
lemma slope_pos{a:ℝ}(h:a<3):0<slope a:=lt_min zero_lt_one (sub_pos.mpr h)
lemma rad_pos{a:ℝ}(h:a<3):0<radius a:=div_pos (slope_pos h) (by norm_num)
lemma ext_m{a:ℝ}(h:a<3):Measurable (ext a):=by
  have d:ContinuousOn (depth a) (Ico (0:ℝ) 1):=fun p q=>(depthD h q.1 q.2).continuousAt.continuousWithinAt
  exact d.measurable_piecewise continuousOn_const measurableSet_Ico
lemma lag_m{a:ℝ}(ha:a<3):Measurable (fun p:ℝ×ℝ=>lag a p.1 p.2):=by
  unfold lag;apply Measurable.ite _ (((ext_m ha).comp (show Continuous (fun p:ℝ×ℝ=>ray p.1 p.2) by unfold ray;fun_prop).measurable).sub ((ext_m ha).comp measurable_fst)) measurable_const
  exact (measurableSet_Ico.preimage measurable_fst).inter (measurableSet_Ioc.preimage measurable_snd)
lemma ray_range {v r:ℝ}(hv:v∈Ico (0:ℝ) 1)(hr:r∈Ioc (0:ℝ) 1):v≤ray v r ∧ ray v r<1:=by
  unfold ray;constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hv.2.le)]
  · linarith [mul_pos hr.1 (sub_pos.mpr hv.2)]
lemma lowerf {a x:ℝ}(ha:a<3)(hx:x∈Ico (0:ℝ) 1):slope a*(1-x)≤f a x:=by
  rw [fac];exact (mul_le_mul_of_nonneg_right (lower ha hx.1 hx.2.le) (sub_nonneg.mpr hx.2.le)).trans_eq (mul_comm _ _)
lemma depth_mono{a:ℝ}(ha:a<3):MonotoneOn (depth a) (Ico (0:ℝ) 1):=by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1) (fun x h=>(depthD ha h.1 h.2).continuousAt.continuousWithinAt)
    (fun x h=>(depthD ha (interior_subset h).1 (interior_subset h).2).hasDerivWithinAt)
  intro x h;exact one_div_nonneg.mpr (positive ha (interior_subset h).1 (interior_subset h).2).le
def slack(a x:ℝ):= -Real.log (1-x)-slope a*depth a x
lemma slackD{a x:ℝ}(ha:a<3)(hx:x∈Ico (0:ℝ) 1):
    HasDerivAt (slack a) (1/(1-x)-slope a*(1/f a x)) x:=by
  have d:=(hasDerivAt_const x (1:ℝ)).fun_sub (hasDerivAt_id' x)
  apply ((d.log (sub_pos.mpr hx.2).ne').fun_neg.fun_sub ((depthD ha hx.1 hx.2).const_mul (slope a))).congr_deriv;ring
lemma slack_mono{a:ℝ}(ha:a<3):MonotoneOn (slack a) (Ico (0:ℝ) 1):=by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1) (fun x h=>(slackD ha h).continuousAt.continuousWithinAt)
    (fun x h=>(slackD ha (interior_subset h)).hasDerivWithinAt)
  intro x h;have k:=interior_subset h;have fp:=positive ha k.1 k.2;have u:=sub_pos.mpr k.2
  rw [sub_nonneg,mul_one_div];exact (div_le_div_iff₀ fp u).2 (by simpa using lowerf ha k)
lemma lag_estimate {a r:ℝ}(ha:a<3)(hr:r∈Ioc (0:ℝ) 1)(v:ℝ):
    0≤lag a v r ∧ slope a*lag a v r≤ -Real.log r:=by
  by_cases hv:v∈Ico (0:ℝ) 1
  · obtain ⟨order,rt⟩:=ray_range hv hr
    have t:ray v r∈Ico (0:ℝ) 1:=⟨hv.1.trans order,rt⟩
    rw [lag,if_pos ⟨hv,hr⟩,ext,if_pos t,ext,if_pos hv]
    refine ⟨sub_nonneg.mpr (depth_mono ha hv t order),?_⟩
    have d:=slack_mono ha hv t order;unfold slack at d
    rw [show 1-ray v r=r*(1-v) by unfold ray;ring,Real.log_mul hr.1.ne' (sub_pos.mpr hv.2).ne'] at d
    linarith
  · rw [lag,if_neg (fun h=>hv h.1),mul_zero];exact ⟨le_rfl,neg_nonneg.mpr (Real.log_nonpos hr.1.le hr.2)⟩
def envelope(r:ℝ):ℝ:=r^(-(1/2:ℝ))
def coeff(a:ℝ)(n:ℕ)(v r:ℝ):ℂ:=((2*radius a*lag a v r:ℝ)*I)^n/(n.factorial:ℂ)
theorem coefficient_bound {a r:ℝ}(ha:a<3)(hr:r∈Ioc (0:ℝ) 1)(n:ℕ)(v:ℝ):
    ‖coeff a n v r‖≤envelope r:=by
  obtain ⟨non,up⟩:=lag_estimate ha hr v
  have p:0≤2*radius a*lag a v r:=mul_nonneg (by have:=rad_pos ha;positivity) non
  have q:2*radius a*lag a v r≤Real.log r*(-(1/2:ℝ)):=by unfold radius;linarith
  unfold coeff envelope;rw [Real.rpow_def_of_pos hr.1]
  simp only [norm_div,norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg non,abs_of_pos (rad_pos ha),abs_of_nonneg (by norm_num:0≤(2:ℝ)),norm_I,mul_one,Complex.norm_natCast]
  exact (Real.pow_div_factorial_le_exp _ p n).trans (Real.exp_le_exp.mpr q)
lemma coeff_m {a:ℝ}(ha:a<3)(n:ℕ):Measurable (fun p:ℝ×ℝ=>coeff a n p.1 p.2):=by
  unfold coeff;exact ((Complex.continuous_ofReal.measurable.comp ((lag_m ha).const_mul (2*radius a))).mul_const I).pow_const n |>.div_const _
lemma env_int:IntervalIntegrable envelope volume 0 1:=intervalIntegral.intervalIntegrable_rpow' (by norm_num)
lemma env_total:(∫r in (0:ℝ)..1,envelope r)=2:=by
  unfold envelope;rw [integral_rpow (Or.inl (by norm_num))];norm_num
end AdS4CFT3.Planar.ComplexMode
