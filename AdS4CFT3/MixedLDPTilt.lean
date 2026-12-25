import AdS4CFT3.MixedLDPLaw
import AdS4CFT3.MixedLDPLegendre
/-! # Exponential tilting at arbitrary real mass, away from the source poles
All probability changes below have the original finite rank normalization. -/
noncomputable section
namespace AdS4CFT3.MassGas.LDP
open AdS4CFT3.MassGas Oscillatory MeasureTheory Real Set Filter
open scoped Topology
lemma log_limit {k:ℕ} (hk:0<k) (m:ℝ) {w:ℝ} (hw:|w|<1):
    Tendsto (fun n:ℕ=>log (Z k n m w)/Tilt.size n) atTop (𝓝 (B (amp k m) w)):=by
  have H:=(Mixed.fredholm_large_N hk m hw).neg
  simp only [Mixed.physical hk,Mixed.free,neg_div,neg_neg] at H
  simpa only [Z,a,Tilt.size,B,amp,neg_mul] using H
lemma P_nneg (k n:ℕ) (m w:ℝ) (E:Set ℝ):0≤P k n m w E:=ENNReal.toReal_nonneg
lemma P_le {k:ℕ} (hk:0<k) (n:ℕ) (m:ℝ) {w:ℝ} (hw:|w|<1) (E:Set ℝ):P k n m w E≤1:=by
  letI:=probability hk n m hw;exact measureReal_le_one
lemma P_mono {k:ℕ} (hk:0<k) (n:ℕ) (m:ℝ) {w:ℝ} (hw:|w|<1) {E G:Set ℝ} (h:E⊆G):P k n m w E≤P k n m w G:=by
  letI:=probability hk n m hw;exact measureReal_mono (preimage_mono h)
lemma P_union {k:ℕ} (hk:0<k) (n:ℕ) (m:ℝ) {w:ℝ} (hw:|w|<1) (E G:Set ℝ):P k n m w (E∪G)≤P k n m w E+P k n m w G:=by
  letI:=probability hk n m hw;exact measureReal_union_le _ _
lemma P_compl {k:ℕ} (hk:0<k) (n:ℕ) (m:ℝ) {w:ℝ} (hw:|w|<1) {E:Set ℝ} (hE:MeasurableSet E):P k n m w Eᶜ=1-P k n m w E:=by
  letI:=probability hk n m hw;exact probReal_compl_eq_one_sub (hE.preimage (ex_cont n).measurable)
lemma eventual_compare {k:ℕ} (hk:0<k) (m:ℝ) {c w v z:ℝ} (hw:|w|<1) (hv:|v|<1)
    {E:Set ℝ} (hE:MeasurableSet E) (h:∀x∈E,c≤(v-w)*x)
    (hz:B (amp k m) v-B (amp k m) w-c<z):
    ∀ᶠ n:ℕ in atTop,P k n m w E≤exp (z*Tilt.size n)*P k n m v E:=by
  have H:=(log_limit hk m hv).sub (log_limit hk m hw)
  filter_upwards [H.eventually (Iio_mem_nhds (show B (amp k m) v-B (amp k m) w<z+c by linarith)),eventually_gt_atTop (0:ℕ)] with n hN hn
  have hs:=size_pos hn
  change log (Z k n m v)/Tilt.size n-log (Z k n m w)/Tilt.size n<z+c at hN
  rw [←sub_div,div_lt_iff₀ hs] at hN
  apply (compare hk hn m c hw hv hE h).trans
  apply mul_le_mul_of_nonneg_right _ (P_nneg ..)
  rw [←exp_log (Z_pos hk n m hv),←exp_log (Z_pos hk n m hw),←exp_sub,←exp_add]
  apply exp_le_exp.mpr;linarith
lemma chernoff {k:ℕ} (hk:0<k) (m:ℝ) {c w v z:ℝ} (hw:|w|<1) (hv:|v|<1)
    {E:Set ℝ} (hE:MeasurableSet E) (h:∀x∈E,c≤(v-w)*x)
    (hz:B (amp k m) v-B (amp k m) w-c<z):
    ∀ᶠ n:ℕ in atTop,P k n m w E≤exp (z*Tilt.size n):=by
  filter_upwards [eventual_compare hk m hw hv hE h hz] with n hN
  exact hN.trans (mul_le_of_le_one_right (exp_pos _).le (P_le hk n m hv E))
lemma typical_right {k:ℕ} (hk:0<k) (m:ℝ) {w y:ℝ} (hw:|w|<1) (hy:flux (amp k m) w<y):
    Tendsto (fun n=>P k n m w (Ici y)) atTop (𝓝 0):=by
  let r:=amp k m
  have hs:=(hasDerivAt_iff_tendsto_slope_left_right.mp (B_deriv r hw)).2.eventually (Iio_mem_nhds hy)
  have h0:∀ᶠ v:ℝ in 𝓝[>] w,w<v:=self_mem_nhdsWithin
  have hh:∀ᶠ v:ℝ in 𝓝 w,v∈Ioo (-1:ℝ) 1:=isOpen_Ioo.mem_nhds (abs_lt.mp hw)
  obtain ⟨v,hv,had,hsl⟩:=(h0.and ((hh.filter_mono nhdsWithin_le_nhds).and hs)).exists
  change slope (B r) w v<y at hsl
  rw [slope_def_field,div_lt_iff₀ (sub_pos.mpr hv)] at hsl
  let z:=(B r v-B r w-(v-w)*y)/2
  have hz:z<0:=by dsimp [z];nlinarith
  have H:=chernoff hk m hw (abs_lt.mpr had) measurableSet_Ici
    (fun x hx=>mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hv.le))
    (z:=z) (by change B r v-B r w-(v-w)*y<z;dsimp [z];nlinarith)
  exact squeeze_zero' (.of_forall fun _=>P_nneg ..) H (tendsto_exp_atBot.comp (size_inf.const_mul_atTop_of_neg hz))
lemma typical_left {k:ℕ} (hk:0<k) (m:ℝ) {w y:ℝ} (hw:|w|<1) (hy:y<flux (amp k m) w):
    Tendsto (fun n=>P k n m w (Iic y)) atTop (𝓝 0):=by
  let r:=amp k m
  have hs:=(hasDerivAt_iff_tendsto_slope_left_right.mp (B_deriv r hw)).1.eventually (Ioi_mem_nhds hy)
  have h0:∀ᶠ v:ℝ in 𝓝[<] w,v<w:=self_mem_nhdsWithin
  have hh:∀ᶠ v:ℝ in 𝓝 w,v∈Ioo (-1:ℝ) 1:=isOpen_Ioo.mem_nhds (abs_lt.mp hw)
  obtain ⟨v,hv,had,hsl⟩:=(h0.and ((hh.filter_mono nhdsWithin_le_nhds).and hs)).exists
  change y<slope (B r) w v at hsl
  rw [slope_def_field,lt_div_iff_of_neg (sub_neg.mpr hv)] at hsl
  let z:=(B r v-B r w-(v-w)*y)/2
  have hz:z<0:=by dsimp [z];nlinarith
  have H:=chernoff hk m hw (abs_lt.mpr had) measurableSet_Iic
    (fun x hx=>mul_le_mul_of_nonpos_left hx (sub_nonpos.mpr hv.le))
    (z:=z) (by change B r v-B r w-(v-w)*y<z;dsimp [z];nlinarith)
  exact squeeze_zero' (.of_forall fun _=>P_nneg ..) H (tendsto_exp_atBot.comp (size_inf.const_mul_atTop_of_neg hz))
theorem typical {k:ℕ} (hk:0<k) (m:ℝ) {w δ:ℝ} (hw:|w|<1) (hδ:0<δ):
    let x:=flux (amp k m) w
    Tendsto (fun n=>P k n m w (Ioo (x-δ) (x+δ))) atTop (𝓝 1):=by
  let x:=flux (amp k m) w
  have hR:=typical_right hk m hw (show x<x+δ by linarith)
  have hL:=typical_left hk m hw (show x-δ<x by linarith)
  have H:=hR.add hL
  rw [zero_add] at H
  have hZ:Tendsto (fun n=>P k n m w (Ioo (x-δ) (x+δ))ᶜ) atTop (𝓝 0):=by
    apply squeeze_zero' (.of_forall fun n=>P_nneg ..) _ H
    exact .of_forall fun n=>(P_mono hk n m hw (by intro y hy;by_contra h;apply hy;exact ⟨lt_of_not_ge (fun hL=>h (Or.inr hL)),lt_of_not_ge (fun hR=>h (Or.inl hR))⟩)).trans (P_union hk n m hw _ _)
  have h1:=tendsto_const_nhds (x:=(1:ℝ))|>.sub hZ
  rw [sub_zero] at h1;apply h1.congr;intro n
  rw [P_compl hk n m hw measurableSet_Ioo];ring
end AdS4CFT3.MassGas.LDP
