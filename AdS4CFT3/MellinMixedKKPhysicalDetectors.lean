import AdS4CFT3.MellinMixedKKThreeRowBinBound
/-!
# All measurable detectors in the physical KK charge

The same absolute finite-shell error bound applies to an arbitrary
Borel efficiency with values in [0,1], not just to one contiguous
charge interval. Thus a detector may have dead zones, multiple disjoint
windows, or a nonconstant efficiency. There is no factor proportional
to its number of windows. The signal is tested in the true coordinate
x, not the auxiliary Stieltjes parameter. The true optical density and
the finite three-edge-row predictor are not individually renormalized.
-/
namespace AdS4CFT3.MellinMixedKKPhysicalDetectors
open Real MeasureTheory Set
open scoped Interval
open MellinMixedKKInwardJets (jet)
open MellinMixedKKPhysicalChargeDensity
open MellinOddKKEdgeCalibratedJets (calibrated δ₁ δ₂)
open MellinMixedKKPhysicalChargeBins (trueMass estimate)
open MellinMixedKKThreeRowBinBound (baselineBias measured_baseline optical_baseline positive_bias)
noncomputable section

/-- A bounded detector; its behaviour outside the charge interval is immaterial. -/
structure Response where
  value : ℝ→ℝ
  measurable : Measurable value
  range : ∀x∈Set.Icc (0:ℝ) 1,value x∈Set.Icc (0:ℝ) 1

instance : CoeFun Response (fun _=>ℝ→ℝ) := ⟨Response.value⟩

def observe (F:Response) (g:ℝ→ℝ) (a b:ℝ):ℝ:=∫x in a..b,F x*g x

theorem Response.integrable (F:Response) {g:ℝ→ℝ} {a b:ℝ}
    (ha:0≤a) (hab:a≤b) (hb:b≤1)
    (G:IntervalIntegrable g volume a b) : IntervalIntegrable (fun x=>F x*g x) volume a b := by
  apply intervalIntegrable_iff.mpr
  apply G.def'.integrable.bdd_mul (c:=1) F.measurable.aestronglyMeasurable
  rw [Set.uIoc_of_le hab]
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
  have d:=F.range x ⟨ha.trans hx.1.le,hx.2.trans hb⟩
  exact (Real.norm_eq_abs ..).trans_le ((abs_of_nonneg d.1).trans_le d.2)

theorem response_band (F:Response) {g l:ℝ→ℝ} {a b:ℝ} (ha:0≤a) (hab:a≤b) (hb:b≤1)
    (G:IntervalIntegrable g volume a b) (L:IntervalIntegrable l volume a b)
    (dom:∀x∈Set.Icc a b,0≤g x-l x) :
    0≤observe F g a b-observe F l a b ∧
    observe F g a b-observe F l a b ≤ (∫x in a..b,g x)-(∫x in a..b,l x) := by
  unfold observe
  have GF:=F.integrable ha hab hb G
  have LF:=F.integrable ha hab hb L
  rw [←intervalIntegral.integral_sub GF LF,←intervalIntegral.integral_sub G L]
  constructor
  · apply intervalIntegral.integral_nonneg hab
    intro x hx
    rw [←mul_sub]
    exact mul_nonneg (F.range _ ⟨ha.trans hx.1,hx.2.trans hb⟩).1 (dom x hx)
  · apply intervalIntegral.integral_mono_on hab (GF.sub LF) (G.sub L)
    intro x hx
    change F x*g x-F x*l x≤g x-l x
    rw [←mul_sub]
    exact mul_le_of_le_one_left (dom x hx) (F.range _ ⟨ha.trans hx.1,hx.2.trans hb⟩).2

theorem weighted_truncation (F:Response) {a b:ℝ} (ha:0≤a) (hab:a≤b) (hb:b≤1) (N:ℕ) :
    0≤observe F physical a b-observe F (predicted jet N) a b ∧
    observe F physical a b-observe F (predicted jet N) a b≤
      K*jet N*MellinMixedKKOpticalBetaRemainder.fifth N := by
  have H:=response_band F ha hab hb (physical_integrable a b) ((predicted_cont jet N).intervalIntegrable ..)
    (fun x hx=>(pointwise ⟨ha.trans hx.1,hx.2.trans hb⟩ N).1)
  exact ⟨H.1,H.2.trans (MellinMixedKKPhysicalChargeBins.truncation ha hab hb N).2⟩

theorem arbitrary_efficiency (F:Response) {m:ℕ} (hm:13≤m) {a b:ℝ} (ha:0≤a) (hab:a≤b) (hb:b≤1) :
    |observe F (predicted (calibrated m) 3) a b-observe F physical a b|≤baselineBias := by
  have P:=response_band F ha hab hb (physical_integrable a b) ((predicted_cont jet 3).intervalIntegrable ..)
    (fun x hx=>(pointwise ⟨ha.trans hx.1,hx.2.trans hb⟩ 3).1)
  have Q:=response_band F ha hab hb ((predicted_cont (calibrated m) 3).intervalIntegrable ..)
    ((predicted_cont jet 3).intervalIntegrable ..) (fun x hx=>(positive_bias ⟨ha.trans hx.1,hx.2.trans hb⟩ m).1)
  have H₁:=P.2.trans (optical_baseline ha hab hb).2
  have H₂:=Q.2.trans (measured_baseline ha hab hb m).2
  have E:K*(δ₁ m/56+δ₂ m/252)≤baselineBias := by
    apply (mul_le_mul_of_nonneg_left (MellinOddKKEdgeCalibratedJets.budget hm) K_pos.le).trans_eq
    unfold K baselineBias;ring
  exact abs_le.mpr ⟨by linarith [Q.1],by linarith [P.1]⟩

/-- A single Borel event may encode arbitrarily many disconnected windows. -/
def selection (s:Set ℝ) (hs:MeasurableSet s) : Response where
  value:=s.indicator (fun _=>1)
  measurable:=measurable_const.indicator hs
  range:=by intro x _;by_cases xs:x∈s <;> simp [Set.indicator,xs]

theorem event_mass {s:Set ℝ} (hs:MeasurableSet s) {m:ℕ} (hm:13≤m) :
    |(∫x in (0:ℝ)..1,s.indicator (fun _=>1) x*predicted (calibrated m) 3 x)-
     (∫x in (0:ℝ)..1,s.indicator (fun _=>1) x*physical x)|≤baselineBias :=
  arbitrary_efficiency (selection s hs) hm le_rfl zero_le_one le_rfl

/-- Bipolar electronics can use a response in [-1,1]. A signed contrast
therefore costs at most twice the single-efficiency bound. -/
def plus (f:ℝ→ℝ) (hf:Measurable f) (small:∀x∈Set.Icc (0:ℝ) 1,|f x|≤1) : Response where
  value:=fun x=>max (f x) 0
  measurable:=hf.max measurable_const
  range:=by
    intro x hx;exact ⟨le_max_right ..,max_le (le_abs_self _ |>.trans (small _ hx)) zero_le_one⟩

def minus (f:ℝ→ℝ) (hf:Measurable f) (small:∀x∈Set.Icc (0:ℝ) 1,|f x|≤1) : Response :=
  plus (fun x=>-f x) hf.neg (fun x hx=>by simpa only [abs_neg] using small x hx)

theorem contrast_decomposition (f:ℝ→ℝ) (hf:Measurable f) (small:∀x∈Set.Icc (0:ℝ) 1,|f x|≤1)
    {g:ℝ→ℝ} (G:IntervalIntegrable g volume 0 1) :
    (∫x in (0:ℝ)..1,f x*g x)=observe (plus f hf small) g 0 1-observe (minus f hf small) g 0 1 := by
  unfold observe
  rw [←intervalIntegral.integral_sub ((plus f hf small).integrable le_rfl zero_le_one le_rfl G)
    ((minus f hf small).integrable le_rfl zero_le_one le_rfl G)]
  apply intervalIntegral.integral_congr;intro x _
  change f x*g x=max (f x) 0*g x-max (-f x) 0*g x
  by_cases pos:0≤f x
  · rw [max_eq_left pos,max_eq_right (neg_nonpos.mpr pos)];ring
  · rw [max_eq_right (le_of_not_ge pos),max_eq_left (neg_nonneg.mpr (le_of_not_ge pos))];ring

theorem signed_detector (f:ℝ→ℝ) (hf:Measurable f) (small:∀x∈Set.Icc (0:ℝ) 1,|f x|≤1)
    {m:ℕ} (hm:13≤m) :
    |(∫x in (0:ℝ)..1,f x*predicted (calibrated m) 3 x)-(∫x in (0:ℝ)..1,f x*physical x)|≤
      2*baselineBias := by
  rw [contrast_decomposition f hf small ((predicted_cont ..).intervalIntegrable ..),
    contrast_decomposition f hf small (physical_integrable ..)]
  have A:=abs_le.mp (arbitrary_efficiency (plus f hf small) hm le_rfl zero_le_one le_rfl)
  have B:=abs_le.mp (arbitrary_efficiency (minus f hf small) hm le_rfl zero_le_one le_rfl)
  exact abs_le.mpr ⟨by linarith [A.1,B.2],by linarith [A.2,B.1]⟩

#print axioms arbitrary_efficiency
#print axioms event_mass
#print axioms signed_detector
end
end AdS4CFT3.MellinMixedKKPhysicalDetectors
