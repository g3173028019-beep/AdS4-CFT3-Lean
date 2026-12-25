import AdS4CFT3.RenyiShapeBoundary
/-! # Reconstruct a normalized shape mode from any bounded Riccati branch
This analytic lift is independent of how the logarithmic slope was obtained
(Volterra iteration, an explicit BPS formula, or another construction). -/
noncomputable section
namespace AdS4CFT3.Renyi.Shape.Lift
open General Filter Real Set MeasureTheory
open scoped Topology
structure Data(H M Q:ℝ) where
  exterior:Exterior H M Q
  v:ℝ→ℝ
  meas:Measurable v
  bound:∀r,H<r→H^2≤v r ∧ v r≤r^2
  deriv:∀r,H<r→HasDerivAt v ((r^4-(v r)^2)/(r^2*f M Q r)) r
def pot {H M Q:ℝ}(s:Data H M Q)(u:ℝ):=u^2*s.v (1/u)/General.F M Q u
def prim {H M Q:ℝ}(s:Data H M Q)(u:ℝ):=∫x in 0..u,pot s x
def mode {H M Q:ℝ}(s:Data H M Q)(r:ℝ):=exp (-prim s (1/r))
lemma potM {H M Q:ℝ}(s:Data H M Q):Measurable (pot s):=by have v:=s.meas;unfold pot General.F;fun_prop
lemma potC {H M Q u:ℝ}(s:Data H M Q)(hp:0<u)(hb:u<1/H):ContinuousAt (pot s) u:=by
  have hr:=reciprocal s.exterior.positive hp hb
  have v:ContinuousAt (fun t:ℝ=>s.v (1/t)) u:=(s.deriv _ hr).continuousAt.comp (continuousAt_const.div continuousAt_id hp.ne')
  have c:Continuous (General.F M Q):=by unfold General.F;fun_prop
  unfold pot;fun_prop (disch:=exact (Fpos s.exterior hp.le hb).ne')
lemma potI {H M Q u:ℝ}(s:Data H M Q)(hu:0≤u)(hb:u<1/H):IntervalIntegrable (pot s) volume 0 u:=by
  have c:Continuous (General.F M Q):=by unfold General.F;fun_prop
  have C:ContinuousOn (fun t:ℝ=>1/General.F M Q t) (uIcc 0 u):=by
    intro t ht;rw [uIcc_of_le hu] at ht;exact (continuousAt_const.div c.continuousAt (Fpos s.exterior ht.1 (ht.2.trans_lt hb)).ne').continuousWithinAt
  have k:=C.intervalIntegrable (μ:=volume)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu] at k ⊢
  apply k.mono' (potM s).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  obtain ⟨l,h⟩:=s.bound _ (reciprocal s.exterior.positive ht.1 (ht.2.trans_lt hb))
  have p:=Fpos s.exterior ht.1.le (ht.2.trans_lt hb)
  change ‖t^2*s.v (1/t)/General.F M Q t‖≤1/General.F M Q t
  rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) ((sq_nonneg H).trans l)) p.le)]
  apply div_le_div_of_nonneg_right _ p.le
  calc t^2*s.v (1/t)≤t^2*(1/t)^2:=mul_le_mul_of_nonneg_left h (sq_nonneg _)
       _=1:=by field_simp [ht.1.ne']
lemma primD {H M Q u:ℝ}(s:Data H M Q)(hp:0<u)(hb:u<1/H):HasDerivAt (prim s) (pot s u) u:=
  intervalIntegral.integral_hasDerivAt_right (potI s hp.le hb) (potM s).stronglyMeasurable.stronglyMeasurableAtFilter (potC s hp hb)
lemma prim_uv {H M Q:ℝ}(s:Data H M Q):Tendsto (fun r=>prim s (1/r)) atTop (𝓝 0):=by
  let b:=1/H/2;have k:=one_div_pos.mpr s.exterior.positive
  have a:0<b:=half_pos k
  have c:=intervalIntegral.continuousOn_primitive_interval' (potI s a.le (half_lt_self k)) (left_mem_uIcc (a:=0) (b:=b)) 0 left_mem_uIcc
  have u:Tendsto (fun r:ℝ=>1/r) atTop (𝓝 (0:ℝ)):=by simpa [one_div] using (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have t:Tendsto (fun r:ℝ=>1/r) atTop (𝓝[uIcc 0 b] 0):=by
    apply tendsto_nhdsWithin_iff.mpr;refine ⟨u,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ),u.eventually (Iio_mem_nhds a)] with r hr hs
    rw [uIcc_of_le a.le];exact ⟨(one_div_pos.mpr hr).le,le_of_lt hs⟩
  simpa only [intervalIntegral.integral_same,Function.comp_def,prim] using c.tendsto.comp t
lemma uv {H M Q:ℝ}(s:Data H M Q):Tendsto (mode s) atTop (𝓝 1):=by
  change Tendsto (fun r=>exp (-(prim s (1/r)))) _ _
  simpa only [Function.comp_def,neg_zero,exp_zero] using (continuous_exp.continuousAt.tendsto.comp (prim_uv s).neg)
lemma positive {H M Q:ℝ}(s:Data H M Q)(r:ℝ):0<mode s r:=exp_pos _
theorem modeD {H M Q r:ℝ}(s:Data H M Q)(hr:H<r):HasDerivAt (mode s) (s.v r/(r^2*f M Q r)*mode s r) r:=by
  have rp:=s.exterior.positive.trans hr;have t:=one_div_pos.mpr rp
  have d:HasDerivAt (fun t:ℝ=>1/t) (-1/r^2) r:=by apply ((hasDerivAt_const r (1:ℝ)).fun_div (hasDerivAt_id' r) rp.ne').congr_deriv;ring
  apply (((primD s t (one_div_lt_one_div_of_lt s.exterior.positive hr)).comp r d).neg.exp).congr_deriv
  change exp (-(prim s (1/r)))*(-(pot s (1/r)*(-1/r^2)))=_
  unfold pot mode;rw [F_eq t.ne',one_div_one_div];field_simp [rp.ne',(s.exterior.outside _ hr).ne'] <;> ring
lemma flux_eq {H M Q r:ℝ}(s:Data H M Q)(hr:H<r):flux M Q (mode s) r=s.v r*mode s r:=by
  unfold flux;rw [(modeD s hr).deriv];field_simp [(s.exterior.positive.trans hr).ne',(s.exterior.outside _ hr).ne'] <;> ring
theorem equation {H M Q r:ℝ}(s:Data H M Q)(hr:H<r):
    HasDerivAt (flux M Q (mode s)) (r^2/f M Q r*mode s r) r:=by
  apply (((s.deriv r hr).fun_mul (modeD s hr)).congr_of_eventuallyEq ?_).congr_deriv
  · field_simp [(s.exterior.positive.trans hr).ne',(s.exterior.outside _ hr).ne'] <;> ring
  · filter_upwards [Ioi_mem_nhds hr] with t ht using flux_eq s ht
end AdS4CFT3.Renyi.Shape.Lift
