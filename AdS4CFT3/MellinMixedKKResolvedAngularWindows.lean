import AdS4CFT3.MellinMixedKKSharpNodeConcentration
/-!
# Finite moment reconstruction for a sharp angular charge window

Consider the detector that accepts reconstructed nodes u≤(1+s²)/2.
Under the true continuum measure its mass equals s. The finite histogram
has a two-sided uniform error ε+1/(Nε⁴), including s=0 and s=1.
Unlike weak convergence of continuous detectors, this theorem controls
the whole cumulative distribution at once and also yields interval masses
by subtracting two windows. Only the first N+1 *inward* jets enter.
-/
namespace AdS4CFT3.MellinMixedKKResolvedAngularWindows
open Real Filter Finset Set MeasureTheory
open scoped unitInterval Interval Topology
open MellinMixedKKInwardJets (jet)
open MellinMixedKKOpticalMoments (coord)
open MellinMixedKKDetectorTomography MellinMixedKKSharpNodeConcentration
noncomputable section

/-- Charge acceptance for all angles t≤s. The discrete approximation uses
the same charge threshold, not a hand-selected subset of sample angles. -/
def read (c:ℕ→ℝ) (N:ℕ) (s:ℝ) : ℝ:=
  ∑k:Fin (N+1),if accepts (coord s) k then mass c N k else 0

def detector (N:ℕ) (s t:ℝ):ℝ := score N (coord s) (angle t)

theorem continuous_detector (N:ℕ) (s:ℝ) : Continuous (detector N s) := by
  unfold detector score; apply continuous_finsetSum;intro k hk
  split_ifs
  · exact (bernstein N k).continuous.comp angle_cont
  · exact continuous_const

theorem exact_integral (N:ℕ) (s:ℝ) :
    read jet N s=∫t in (0:ℝ)..1,detector N s t := by
  unfold read detector score
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl;intro k hk
    split_ifs <;> simp [mass_optical]
  · intro k hk;split_ifs
    · exact ((bernstein N k).continuous.comp angle_cont).intervalIntegrable ..
    · exact continuous_const.intervalIntegrable ..

/-- Integrate a continuous window 0≤F≤1 by cutting at the edges of
its explicit transition layer. Nothing is required at the discontinuity. -/
theorem layer_bound {F:ℝ→ℝ} (hc:Continuous F) {s ε Q:ℝ} (hs:s∈Set.Icc (0:ℝ) 1)
    (he:0<ε) (hq:0≤Q) (unit:∀t,0≤F t ∧ F t≤1)
    (before:∀t,t∈Set.Icc (0:ℝ) 1→t+ε≤s→1-Q≤F t)
    (after:∀t,t∈Set.Icc (0:ℝ) 1→s+ε≤t→F t≤Q) :
    |(∫t in (0:ℝ)..1,F t)-s|≤ε+Q := by
  let area (a b:ℝ):ℝ:=∫t in a..b,F t
  have bounds (a b:ℝ) (h:a≤b): 0≤area a b ∧ area a b≤ b-a := by
    refine ⟨intervalIntegral.integral_nonneg h (fun t _=>(unit t).1),?_⟩
    have H:=intervalIntegral.integral_mono_on (μ:=volume) (f:=F) (g:=fun _=>1) h
      (hc.intervalIntegrable ..) (continuous_const.intervalIntegrable ..) (fun t _=>(unit t).2)
    simpa only [area,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] using H
  have split (u:ℝ) : area 0 u+area u 1=area 0 1 :=
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable ..) (hc.intervalIntegrable ..)
  have all:=bounds 0 1 zero_le_one
  change |area 0 1-s|≤ε+Q
  rw [abs_le];constructor
  · by_cases b:0≤s-ε
    · have ub:s-ε≤1:=by linarith [hs.2]
      have H:=intervalIntegral.integral_mono_on (μ:=volume) (f:=fun _=>1-Q) (g:=F) b
        (continuous_const.intervalIntegrable ..) (hc.intervalIntegrable ..)
        (fun t ht=>before t ⟨ht.1,ht.2.trans ub⟩ (by linarith [ht.2]))
      have v:(s-ε)*(1-Q)≤area 0 (s-ε):=by simpa only [area,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] using H
      have pos:0≤(1-(s-ε))*Q:=mul_nonneg (by linarith) hq
      linarith [split (s-ε),(bounds (s-ε) 1 ub).1]
    · linarith
  · by_cases b:s+ε≤1
    · have ll:0≤s+ε:=by linarith [hs.1]
      have H:=intervalIntegral.integral_mono_on (μ:=volume) (f:=F) (g:=fun _=>Q) b
        (hc.intervalIntegrable ..) (continuous_const.intervalIntegrable ..)
        (fun t ht=>after t ⟨ll.trans ht.1,ht.2⟩ ht.1)
      have v:area (s+ε) 1≤(1-(s+ε))*Q:=by simpa only [area,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] using H
      have m:0≤(s+ε)*Q:=mul_nonneg ll hq
      linarith [split (s+ε),(bounds 0 (s+ε) ll).2]
    · linarith

/-- Kolmogorov-type bound valid simultaneously for all cut positions.
The radius ε is freely selectable to balance angular and finite-node error. -/
theorem finite_cdf {N:ℕ} (hN:0<N) {s ε:ℝ} (hs:s∈Set.Icc (0:ℝ) 1) (he:0<ε) :
    |read jet N s-s|≤ε+1/((N:ℝ)*ε^4) := by
  rw [exact_integral]
  exact layer_bound (continuous_detector N s) hs he (by positivity)
    (fun t=>bounds ..) (fun _ ht=>upper_leak hN hs ht he) (fun _ ht=>lower_leak hN hs ht he)

/-- All moving windows, without assuming that their endpoints converge. -/
theorem uniform {s:ℕ→ℝ} (hs:∀N,s N∈Set.Icc (0:ℝ) 1) :
    Tendsto (fun N=>read jet N (s N)-s N) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds];intro δ hδ
  let ε:=δ/2
  have he : 0<ε:=by dsimp [ε];linarith
  have den:Tendsto (fun N:ℕ=>(N:ℝ)*ε^4) atTop atTop:=tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have rem:Tendsto (fun N:ℕ=>1/((N:ℝ)*ε^4)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop den
  filter_upwards [eventually_gt_atTop 0,rem.eventually_lt_const he] with N hN hb
  have H:=finite_cdf hN (hs N) he
  rw [Real.dist_eq,sub_zero]
  apply H.trans_lt;dsimp [ε] at *;linarith

/-- The interval (coord(a),coord(b)] has exact continuum mass b−a.
The two moving endpoints may approach either support endpoint. -/
theorem bins {a b:ℕ→ℝ} (aDom:∀N,a N∈Set.Icc (0:ℝ) 1) (bDom:∀N,b N∈Set.Icc (0:ℝ) 1) :
    Tendsto (fun N=>(read jet N (b N)-read jet N (a N))-(b N-a N)) atTop (𝓝 0) := by
  have E:=(uniform bDom).sub (uniform aDom)
  rw [sub_zero] at E
  apply E.congr
  intro N;ring

#print axioms finite_cdf
#print axioms bins
end
end AdS4CFT3.MellinMixedKKResolvedAngularWindows
