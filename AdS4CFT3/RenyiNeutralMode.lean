import AdS4CFT3.RenyiRiccatiNeutral
/-! # The normalized physical neutral shape mode from its constructed slope
The upper barrier v≤r² makes the boundary integral finite after u=1/r.
No boundary solution, near-boundary series, or numerical shooting input. -/
noncomputable section
namespace AdS4CFT3.Renyi.Shape.Neutral
open General Filter Real Set MeasureTheory
open scoped Topology
def pot(q:ℝ)(hq:0<q)(u:ℝ):=u^2*slope q hq (1/u)/General.F (Ordinary.mass (Ordinary.root q)) 0 u
def intPot(q:ℝ)(hq:0<q)(u:ℝ):=∫s in 0..u,pot q hq s
def mode(q:ℝ)(hq:0<q)(r:ℝ):=exp (-(intPot q hq (1/r)))
lemma potM {q:ℝ}(hq:0<q):Measurable (pot q hq):=by
  have t:Measurable (time q (Ordinary.root q)):=by unfold time;fun_prop
  have v:Measurable (slope q hq):=(Average.valueM _).comp t
  unfold pot General.F;fun_prop
lemma potC {q u:ℝ}(hq:0<q)(hp:0<u)(hb:u<1/(Ordinary.root q)):ContinuousAt (pot q hq) u:=by
  have hr:=reciprocal (Ordinary.root_pos hq) hp hb
  have v:ContinuousAt (fun t:ℝ=>slope q hq (1/t)) u:=(slopeD hq hr).continuousAt.comp (continuousAt_const.div continuousAt_id hp.ne')
  have c:Continuous (General.F (Ordinary.mass (Ordinary.root q)) 0):=by unfold General.F;fun_prop
  unfold pot;fun_prop (disch:=exact (Fpos (neutral_exterior hq) hp.le hb).ne')
lemma potI {q u:ℝ}(hq:0<q)(hu:0≤u)(hb:u<1/(Ordinary.root q)):IntervalIntegrable (pot q hq) volume 0 u:=by
  let H:=Ordinary.root q;let M:=Ordinary.mass H
  have c:Continuous (General.F M 0):=by unfold General.F;fun_prop
  have C:ContinuousOn (fun t:ℝ=>1/General.F M 0 t) (uIcc 0 u):=by
    intro t ht;rw [uIcc_of_le hu] at ht;exact (continuousAt_const.div c.continuousAt (Fpos (neutral_exterior hq) ht.1 (ht.2.trans_lt hb)).ne').continuousWithinAt
  have k:=C.intervalIntegrable (μ:=volume)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu] at k ⊢
  apply k.mono' (potM hq).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have Hlt:=reciprocal (Ordinary.root_pos hq) ht.1 (ht.2.trans_lt hb)
  have ⟨lo,hi⟩:=range hq Hlt
  have pos:0<General.F M 0 t:=Fpos (neutral_exterior hq) ht.1.le (ht.2.trans_lt hb)
  have a:0≤slope q hq (1/t):=(sq_nonneg _).trans lo
  change ‖t^2*slope q hq (1/t)/General.F M 0 t‖≤1/General.F M 0 t
  rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) a) pos.le)]
  apply div_le_div_of_nonneg_right _ pos.le
  calc t^2*slope q hq (1/t) ≤ t^2*(1/t)^2:=mul_le_mul_of_nonneg_left hi (sq_nonneg _)
       _=1:=by field_simp [ht.1.ne']
lemma intD {q u:ℝ}(hq:0<q)(hp:0<u)(hb:u<1/(Ordinary.root q)):HasDerivAt (intPot q hq) (pot q hq u) u:=
  intervalIntegral.integral_hasDerivAt_right (potI hq hp.le hb) (potM hq).stronglyMeasurable.stronglyMeasurableAtFilter (potC hq hp hb)
lemma int_uv {q:ℝ}(hq:0<q):Tendsto (fun r=>intPot q hq (1/r)) atTop (𝓝 0):=by
  let s:=1/(Ordinary.root q)/2
  have k:=one_div_pos.mpr (Ordinary.root_pos hq)
  have a:0<s:=half_pos k
  have b:s<1/(Ordinary.root q):=half_lt_self k
  have c:=intervalIntegral.continuousOn_primitive_interval' (potI hq a.le b) (left_mem_uIcc (a:=0) (b:=s)) 0 left_mem_uIcc
  have u:Tendsto (fun r:ℝ=>1/r) atTop (𝓝 (0:ℝ)):=by simpa [one_div] using (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have t:Tendsto (fun r:ℝ=>1/r) atTop (𝓝[uIcc 0 s] 0):=by
    apply tendsto_nhdsWithin_iff.mpr;refine ⟨u,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ),u.eventually (Iio_mem_nhds a)] with r hr hs
    rw [uIcc_of_le a.le];exact ⟨(one_div_pos.mpr hr).le,le_of_lt hs⟩
  simpa only [intervalIntegral.integral_same,Function.comp_def,intPot] using c.tendsto.comp t
lemma uv {q:ℝ}(hq:0<q):Tendsto (mode q hq) atTop (𝓝 1):=by
  change Tendsto (fun r=>exp (-(intPot q hq (1/r)))) _ _
  exact (by simpa only [Function.comp_def,neg_zero,Real.exp_zero] using (continuous_exp.continuousAt.tendsto.comp (int_uv hq).neg))
lemma positive {q:ℝ}(hq:0<q)(r:ℝ):0<mode q hq r:=exp_pos _
theorem modeD {q r:ℝ}(hq:0<q)(hr:Ordinary.root q<r):HasDerivAt (mode q hq)
    (slope q hq r/(r^2*f (Ordinary.mass (Ordinary.root q)) 0 r)*mode q hq r) r:=by
  let H:=Ordinary.root q;let M:=Ordinary.mass H
  have rp:0<r:=(Ordinary.root_pos hq).trans hr
  have t:=one_div_pos.mpr rp
  have d:HasDerivAt (fun t:ℝ=>1/t) (-1/r^2) r:=by apply ((hasDerivAt_const r (1:ℝ)).fun_div (hasDerivAt_id' r) rp.ne').congr_deriv;ring
  have p:=((intD hq t (one_div_lt_one_div_of_lt (Ordinary.root_pos hq) hr)).comp r d).neg.exp
  apply p.congr_deriv
  change exp (-(intPot q hq (1/r)))*(-(pot q hq (1/r)*(-1/r^2)))=_
  unfold pot mode;rw [F_eq t.ne',one_div_one_div];field_simp [rp.ne',((neutral_exterior hq).outside _ hr).ne'] <;> ring
lemma flux_eq {q r:ℝ}(hq:0<q)(hr:Ordinary.root q<r):flux (Ordinary.mass (Ordinary.root q)) 0 (mode q hq) r=slope q hq r*mode q hq r:=by
  unfold flux;rw [(modeD hq hr).deriv];field_simp [((Ordinary.root_pos hq).trans hr).ne',((neutral_exterior hq).outside _ hr).ne'] <;> ring
theorem field_equation {q r:ℝ}(hq:0<q)(hr:Ordinary.root q<r):
    HasDerivAt (flux (Ordinary.mass (Ordinary.root q)) 0 (mode q hq)) (r^2/f (Ordinary.mass (Ordinary.root q)) 0 r*mode q hq r) r:=by
  apply (((slopeD hq hr).fun_mul (modeD hq hr)).congr_of_eventuallyEq ?_).congr_deriv
  · field_simp [((Ordinary.root_pos hq).trans hr).ne',((neutral_exterior hq).outside _ hr).ne'] <;> ring
  · filter_upwards [Ioi_mem_nhds hr] with t ht using flux_eq hq ht
end AdS4CFT3.Renyi.Shape.Neutral
