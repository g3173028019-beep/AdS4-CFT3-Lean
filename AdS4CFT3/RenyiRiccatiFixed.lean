import AdS4CFT3.RenyiRiccatiBox
/-! # Existence of the singular Riccati solution by dominated monotone iteration
The limit solves the actual averaging equation. This gives differentiability
in the open interval and the logarithmic-slope ODE; no ODE solution is
accepted as data. -/
noncomputable section
namespace AdS4CFT3.Renyi.Shape.Average
open MeasureTheory Filter Set Real
open scoped Topology
def src(b:Box)(t:ℝ):=b.rhs t (value b t)
lemma srcM(b:Box):Measurable (src b):=b.rhsC.measurable.comp (measurable_id.prodMk (valueM b))
lemma bounded(b:Box){t s:ℝ}(hs:s∈Ioc 0 t){v:ℝ}(h:v∈Icc b.lo (b.up s)):
    ‖b.rhs s v‖≤|b.lo|+|b.up t|:=by
  rw [Real.norm_eq_abs,abs_le]
  obtain ⟨l,r⟩:=rhs_in b hs.1.le h
  have u:=b.upMono hs.1.le (hs.1.le.trans hs.2) hs.2
  constructor <;> linarith [abs_nonneg b.lo,abs_nonneg (b.up t),neg_le_abs b.lo,le_abs_self (b.up t)]
lemma srcI(b:Box){t:ℝ}(ht:0≤t):IntervalIntegrable (src b) volume 0 t:=by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  have κ:IntegrableOn (fun _:ℝ=>|b.lo|+|b.up t|) (Ioc 0 t) volume:=by simp
  apply κ.mono' (srcM b).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using bounded b hs (value_bound b s hs.1.le)
lemma fixed(b:Box){t:ℝ}(ht:0<t):value b t=(∫s in 0..t,src b s)/t:=by
  have h:Tendsto (fun n:ℕ=>∫s in 0..t,b.rhs s (seq b n s)) atTop (𝓝 (∫s in 0..t,src b s)):=by
    simp only [intervalIntegral.integral_of_le ht.le]
    apply tendsto_integral_of_dominated_convergence (fun _:ℝ=>|b.lo|+|b.up t|)
    · intro n;exact (composite b (seq_bounds b n).1).aestronglyMeasurable
    · simp
    · intro n;filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using bounded b hs ((seq_bounds b n).2 s hs.1.le)
    · apply Eventually.of_forall;intro s
      have c:Continuous (fun v:ℝ=>b.rhs s v):=b.rhsC.comp (continuous_const.prodMk continuous_id)
      exact c.continuousAt.tendsto.comp (limit b s)
  apply tendsto_nhds_unique ((limit b t).comp (tendsto_add_atTop_nat 1))
  simpa only [Function.comp_def,seq,step,if_pos ht] using h.div_const t
lemma primitiveC(b:Box){t:ℝ}(ht:0<t):ContinuousAt (fun t=>∫s in 0..t,src b s) t:=by
  let T:=t+1
  have hT:0≤T:=by dsimp [T];linarith
  have inside:t∈Icc 0 T:=⟨ht.le,by dsimp [T];linarith⟩
  have h:=intervalIntegral.continuousOn_primitive_interval' (srcI b hT) left_mem_uIcc
  rw [uIcc_of_le hT] at h
  exact (h t inside).continuousAt (Icc_mem_nhds ht (by dsimp [T];linarith))
lemma valueC(b:Box){t:ℝ}(ht:0<t):ContinuousAt (value b) t:=by
  apply ((primitiveC b ht).div continuousAt_id ht.ne').congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs using fixed b hs
theorem valueD(b:Box){t:ℝ}(ht:0<t):HasDerivAt (value b) ((b.rhs t (value b t)-value b t)/t) t:=by
  have c:ContinuousAt (src b) t:=b.rhsC.continuousAt.comp (continuousAt_id.prodMk (valueC b ht))
  have p:=intervalIntegral.integral_hasDerivAt_right (srcI b ht.le) (srcM b).stronglyMeasurable.stronglyMeasurableAtFilter c
  apply ((p.fun_div (hasDerivAt_id' t) ht.ne').congr_of_eventuallyEq ?_).congr_deriv
  · have e:∫s in 0..t,src b s=value b t*t:=((eq_div_iff ht.ne').mp (fixed b ht)).symm
    rw [e];unfold src;field_simp [ht.ne'] <;> ring
  · filter_upwards [Ioi_mem_nhds ht] with s hs using fixed b hs
end AdS4CFT3.Renyi.Shape.Average
