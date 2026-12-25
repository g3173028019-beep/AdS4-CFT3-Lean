import AdS4CFT3.RenyiShapeFactor
/-! # Monotone Volterra construction in a moving slab
For the replica logarithmic derivative the horizon is a singular endpoint.
After changing variables t=(r−H)^q, the nonlinear ODE becomes an averaging
equation. This module constructs a monotone, bounded sequence of continuous
approximants, without using an existence postulate. -/
noncomputable section
namespace AdS4CFT3.Renyi.Shape.Average
open MeasureTheory Filter Set Real
open scoped Topology
structure Box where
  lo:ℝ
  up:ℝ→ℝ
  rhs:ℝ→ℝ→ℝ
  upC:Continuous up
  rhsC:Continuous (fun p:ℝ×ℝ=>rhs p.1 p.2)
  upMono:MonotoneOn up (Ici 0)
  zero:up 0=lo
  lower:∀t,0≤t→lo≤ rhs t lo
  upper:∀t,0≤t→ rhs t (up t)≤up t
  nondec:∀t,0≤t→MonotoneOn (rhs t) (Icc lo (up t))
def step(b:Box)(v:ℝ→ℝ)(t:ℝ):=if 0<t then (∫s in 0..t,b.rhs s (v s))/t else b.lo
def seq(b:Box):ℕ→ℝ→ℝ
  | 0=>fun _=>b.lo
  | n+1=>step b (seq b n)
def inBox(b:Box)(v:ℝ→ℝ):Prop:=∀t,0≤t→v t∈Icc b.lo (b.up t)
lemma lowUp(b:Box){t:ℝ}(h:0≤t):b.lo≤b.up t:=by rw [←b.zero];exact b.upMono (by simp) h h
lemma rhs_in(b:Box){t v:ℝ}(h:0≤t)(hv:v∈Icc b.lo (b.up t)):b.rhs t v∈Icc b.lo (b.up t):=by
  have z:=lowUp b h
  exact ⟨(b.lower t h).trans (b.nondec t h ⟨le_rfl,z⟩ hv hv.1),(b.nondec t h hv ⟨z,le_rfl⟩ hv.2).trans (b.upper t h)⟩
lemma composite(b:Box){v:ℝ→ℝ}(c:Continuous v):Continuous (fun t=>b.rhs t (v t)):=b.rhsC.comp (continuous_id.prodMk c)
lemma step_bound(b:Box){v:ℝ→ℝ}(c:Continuous v)(hv:inBox b v):inBox b (step b v):=by
  intro t ht
  rcases eq_or_lt_of_le ht with rfl|hp
  · simp [step,b.zero]
  rw [step,if_pos hp];have C:IntervalIntegrable (fun t=>b.rhs t (v t)) volume 0 t:=(composite b c).intervalIntegrable _ _
  have low:=intervalIntegral.integral_mono_on hp.le (intervalIntegrable_const (c:=b.lo)) C
    (fun s hs=>(rhs_in b hs.1 (hv s hs.1)).1)
  have hi:=intervalIntegral.integral_mono_on hp.le C (intervalIntegrable_const (c:=b.up t))
    (fun s hs=>((rhs_in b hs.1 (hv s hs.1)).2).trans (b.upMono hs.1 hp.le hs.2))
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at low hi
  constructor
  · apply (le_div_iff₀ hp).2;simpa [mul_comm] using low
  · apply (div_le_iff₀ hp).2;simpa [mul_comm] using hi
lemma stepC(b:Box){v:ℝ→ℝ}(c:Continuous v)(hv:inBox b v):Continuous (step b v):=by
  apply continuous_iff_continuousAt.2;intro t
  rcases lt_trichotomy t 0 with minus|rfl|plus
  · apply continuousAt_const.congr_of_eventuallyEq;filter_upwards [Iio_mem_nhds minus] with s hs;exact if_neg (not_lt.mpr (le_of_lt hs))
  · apply continuousAt_iff_continuous_left'_right'.2;constructor
    · unfold ContinuousWithinAt;rw [step,if_neg (lt_irrefl 0)];apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs;exact (if_neg (not_lt.mpr (le_of_lt hs)) : step b v s=b.lo).symm
    · unfold ContinuousWithinAt;rw [show step b v 0=b.lo by simp [step]]
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=b.lo))
        (by simpa only [b.zero] using b.upC.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0)))
      · filter_upwards [self_mem_nhdsWithin] with s hs using (step_bound b c hv s (le_of_lt hs)).1
      · filter_upwards [self_mem_nhdsWithin] with s hs using (step_bound b c hv s (le_of_lt hs)).2
  · have cc:=composite b c
    have h:HasDerivAt (fun z=>∫s in 0..z,b.rhs s (v s)) (b.rhs t (v t)) t:=intervalIntegral.integral_hasDerivAt_right (cc.intervalIntegrable 0 t)
       cc.stronglyMeasurable.stronglyMeasurableAtFilter cc.continuousAt
    apply (h.continuousAt.div continuousAt_id plus.ne').congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds plus] with s hs;exact if_pos hs
lemma seq_bounds(b:Box)(n:ℕ):Continuous (seq b n) ∧ inBox b (seq b n):=by
  induction n with
  | zero=>exact ⟨continuous_const,fun _ h=>⟨le_rfl,lowUp b h⟩⟩
  | succ n ih=>exact ⟨stepC b ih.1 ih.2,step_bound b ih.1 ih.2⟩
lemma step_mono(b:Box){v w:ℝ→ℝ}(vc:Continuous v)(wc:Continuous w)(vb:inBox b v)(wb:inBox b w)
    (h:∀t,0≤t→v t≤w t)(t:ℝ):step b v t≤step b w t:=by
  by_cases ht:0<t
  · simp only [step,if_pos ht];apply div_le_div_of_nonneg_right _ ht.le
    apply intervalIntegral.integral_mono_on ht.le ((composite b vc).intervalIntegrable _ _) ((composite b wc).intervalIntegrable _ _)
    exact fun s hs=>b.nondec s hs.1 (vb s hs.1) (wb s hs.1) (h s hs.1)
  · simp [step,ht]
lemma successive(b:Box)(n:ℕ)(t:ℝ):seq b n t≤seq b (n+1) t:=by
  induction n generalizing t with
  | zero=>
    by_cases ht:0≤t
    · exact ((seq_bounds b 1).2 t ht).1
    · simp [seq,step,not_lt.mpr (le_of_lt (lt_of_not_ge ht))]
  | succ n ih=>exact step_mono b (seq_bounds b n).1 (seq_bounds b (n+1)).1 (seq_bounds b n).2 (seq_bounds b (n+1)).2 (fun s _=>ih s) t
lemma seq_neg(b:Box)(n:ℕ){t:ℝ}(h:t≤0):seq b n t=b.lo:=by cases n <;> simp [seq,step,not_lt.mpr h]
def value(b:Box)(t:ℝ):=⨆n:ℕ,seq b n t
theorem limit(b:Box)(t:ℝ):Tendsto (fun n=>seq b n t) atTop (𝓝 (value b t)):=by
  apply tendsto_atTop_ciSup (monotone_nat_of_le_succ (fun n=>successive b n t))
  by_cases h:0≤t
  · exact ⟨b.up t,by rintro z ⟨n,rfl⟩;exact ((seq_bounds b n).2 t h).2⟩
  · exact ⟨b.lo,by rintro z ⟨n,rfl⟩;change seq b n t≤b.lo;rw [seq_neg b n (le_of_lt (lt_of_not_ge h))]⟩
lemma value_bound(b:Box):inBox b (value b):=by
  intro t ht;exact (isClosed_Icc.mem_of_tendsto (limit b t)) (Eventually.of_forall (fun n=>(seq_bounds b n).2 t ht))
lemma valueM(b:Box):Measurable (value b):=measurable_of_tendsto_metrizable (fun n=>(seq_bounds b n).1.measurable) (tendsto_pi_nhds.mpr (limit b))
end AdS4CFT3.Renyi.Shape.Average
