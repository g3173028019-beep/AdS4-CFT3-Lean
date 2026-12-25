import AdS4CFT3.SpectralLaplace

/-! # Exponentially sharp concentration of short-range pair modes
The rank-varying measures are the original normalized positive matrix laws.
Chernoff bounds use nonzero two-sided source estimates, not a conjectured CLT. -/
noncomputable section
namespace AdS4CFT3.MassGas.Spectral
open AdS4CFT3.MassGas Oscillatory QuantumGas Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

lemma size_pos {n:ℕ} (hn:0<n) : 0<Tilt.size n := by unfold Tilt.size;positivity
lemma tail_bound {k:ℕ} (hk:0<k) (l:ℕ) {t x:ℝ} (ht:good l t)
    (hD:0<D k+2*t/modeRate k l) (hd:Tilt.rate k+t*x<feeL k l t) :
    ∃b:ℝ,0<b ∧ ∀ᶠ n:ℕ in atTop,
      (ensemble k n).real {p:Vec n| -t*(x*Tilt.size n)≤ -t*y k l p}≤exp (-b*Tilt.size n) := by
  let d:=(feeL k l t-(Tilt.rate k+t*x))/3
  have hpos:0<d := by unfold d;linarith
  have hL := eventual_fee hk ht hD (show feeL k l t-d<feeL k l t by linarith)
  have hU := (canonical_free_large_N hk).eventually (Iio_mem_nhds (show Tilt.rate k<Tilt.rate k+d by linarith))
  refine ⟨d,hpos,?_⟩
  filter_upwards [hL,hU,eventually_gt_atTop (0:ℕ)] with n hL hU hn
  have hA:=size_pos hn
  change feeL k l t-d<fee k n l t/Tilt.size n at hL
  change canonicalFree k n/Tilt.size n<Tilt.rate k+d at hU
  rw [lt_div_iff₀ hA] at hL
  rw [div_lt_iff₀ hA] at hU
  have := probability hk n
  let μ:=ensemble k n
  let W (p:Vec n) := -t*y k l p
  have hI:Integrable (fun p:Vec n=>exp (1*W p)) μ := by simpa [W,μ] using mgf_int hk n l t
  have hCher:=measure_ge_le_exp_mul_mgf (X:=W) (-t*(x*Tilt.size n)) (show 0≤(1:ℝ) by norm_num) hI
  have hm:mgf W μ 1=mgf (@y n k l) μ (-t) := by simp [mgf,W]
  change μ.real {p : Vec n| -t*(x*Tilt.size n)≤ W p}≤_
  apply hCher.trans;rw [hm,←exp_cgf (mgf_int hk n l t),←exp_add]
  apply exp_le_exp.mpr
  unfold fee at hL
  have hdEq:d*3=feeL k l t-(Tilt.rate k+t*x) := by dsimp [d];ring
  change _+cgf (@y n k l) (ensemble k n) (-t)≤_
  nlinarith only [hL,hU,congrArg (fun z:ℝ=>z*Tilt.size n) hdEq]

def scaledMode {n:ℕ} (k l:ℕ) (p:Vec n) := y k l p/Tilt.size n

lemma one_tail_upper {k:ℕ} (hk:0<k) (l:ℕ) {a:ℝ} (ha:v k l<a) :
    ∃b:ℝ,0<b ∧ ∀ᶠ n:ℕ in atTop,(ensemble k n).real {p:Vec n|a≤scaledMode k l p}≤exp (-b*Tilt.size n) := by
  have hs:=(hasDerivAt_iff_tendsto_slope_left_right.mp (feeL_deriv hk l)).1.eventually (Iio_mem_nhds ha)
  have h0:∀ᶠ t:ℝ in 𝓝[<] 0,t<0 := self_mem_nhdsWithin
  obtain ⟨t,ht,had,hsl⟩:=(h0.and (((admissible hk l).filter_mono nhdsWithin_le_nhds).and hs)).exists
  change slope (feeL k l) 0 t<a at hsl
  rw [slope_def_field,feeL_zero hk,sub_zero,div_lt_iff_of_neg ht] at hsl
  obtain ⟨b,hb,h⟩:=tail_bound hk l had.1 had.2 (show Tilt.rate k+t*a<feeL k l t by nlinarith)
  refine ⟨b,hb,?_⟩;filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n hn hp
  have := probability hk n
  apply le_trans _ hn;refine measureReal_mono ?_ (measure_ne_top _ _);intro p hsym
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (size_pos hp)).mp hsym) (neg_nonneg.mpr ht.le)

lemma one_tail_lower {k:ℕ} (hk:0<k) (l:ℕ) {a:ℝ} (ha:a<v k l) :
    ∃b:ℝ,0<b ∧ ∀ᶠ n:ℕ in atTop,(ensemble k n).real {p:Vec n|scaledMode k l p≤a}≤exp (-b*Tilt.size n) := by
  have hs:=(hasDerivAt_iff_tendsto_slope_left_right.mp (feeL_deriv hk l)).2.eventually (Ioi_mem_nhds ha)
  have h0:∀ᶠ t:ℝ in 𝓝[>] 0,0<t := self_mem_nhdsWithin
  obtain ⟨t,ht,had,hsl⟩:=(h0.and (((admissible hk l).filter_mono nhdsWithin_le_nhds).and hs)).exists
  change a<slope (feeL k l) 0 t at hsl
  rw [slope_def_field,feeL_zero hk,sub_zero,lt_div_iff₀ ht] at hsl
  obtain ⟨b,hb,h⟩:=tail_bound hk l had.1 had.2 (show Tilt.rate k+t*a<feeL k l t by nlinarith)
  refine ⟨b,hb,?_⟩;filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n hn hp
  have := probability hk n
  apply le_trans _ hn;refine measureReal_mono ?_ (measure_ne_top _ _);intro p hsym
  exact mul_le_mul_of_nonpos_left ((div_le_iff₀ (size_pos hp)).mp hsym) (neg_nonpos.mpr ht.le)

theorem concentration {k:ℕ} (hk:0<k) (l:ℕ) {δ:ℝ} (hδ:0<δ) :
    ∃b:ℝ,0<b ∧ ∀ᶠ n:ℕ in atTop,(ensemble k n).real {p:Vec n|δ≤|scaledMode k l p-v k l|}≤2*exp (-b*Tilt.size n) := by
  obtain ⟨b,hb,hB⟩:=one_tail_upper hk l (a:=v k l+δ) (by linarith)
  obtain ⟨c,hc,hC⟩:=one_tail_lower hk l (a:=v k l-δ) (by linarith)
  refine ⟨min b c,lt_min hb hc,?_⟩
  filter_upwards [hB,hC] with n h1 h2
  have := probability hk n
  have hsub:{p:Vec n|δ≤|scaledMode k l p-v k l|}⊆{p|v k l+δ≤scaledMode k l p}∪{p|scaledMode k l p≤v k l-δ} := by
    intro p hp;change δ≤|scaledMode k l p-v k l| at hp;rw [le_abs] at hp
    rcases hp with h|h
    · exact Or.inl (by change v k l+δ≤_;linarith)
    · exact Or.inr (by change _≤v k l-δ;linarith)
  apply (measureReal_mono hsub).trans ((measureReal_union_le ..).trans _)
  apply (add_le_add h1 h2).trans
  rw [two_mul];gcongr <;> first | exact min_le_left .. | exact min_le_right .. | exact Tilt.size_nonneg n

end AdS4CFT3.MassGas.Spectral
