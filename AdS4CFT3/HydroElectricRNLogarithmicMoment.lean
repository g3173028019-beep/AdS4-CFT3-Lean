import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-!
# The first nonconvergent real-frequency moment of finite-bias absorption

A true frequency density with a `C/ω⁴` tail has a logarithmic, not a
power-law, third moment. The coefficient is measurable by an ordinary
finite window; no distributional or Hadamard subtraction is used here.
-/
noncomputable section
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
open Real Filter Set MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet.Moment

def thirdCut (F : ℝ→ℝ) (x : ℝ) := ∫ω in (1:ℝ)..x,ω^3*F ω

theorem third_cut_negative (F : ℝ→ℝ) (x : ℝ) : thirdCut (fun t=> -F t) x= -thirdCut F x := by
  simp only [thirdCut,mul_neg,intervalIntegral.integral_neg]

/-- A pointwise lower bound on ω⁴F produces an affine lower bound in
log physical frequency for the primitive. The low-frequency constant
is left explicit rather than estimated from unknown infrared data. -/
theorem third_floor {F : ℝ→ℝ} (f : Continuous F) {m r : ℝ} (rp : 0<r)
    (h : ∀x≥r,m≤x^4*F x) {x : ℝ} (rx : r≤x) :
    m*(Real.log x-Real.log r)≤thirdCut F x-thirdCut F r := by
  let g:=fun z:ℝ=>z^3*F z; have gc:Continuous g := (continuous_id.pow 3).mul f
  have e:0∉uIcc r x := by rw [uIcc_of_le rx]; exact fun hz=>(not_le_of_gt rp) hz.1
  have invInt:IntervalIntegrable (fun z:ℝ=>z⁻¹) volume r x := by
    apply ContinuousOn.intervalIntegrable; exact continuousOn_id.inv₀ (fun z hz nz=>e (nz ▸ hz))
  have mono:=intervalIntegral.integral_mono_on (μ:=volume) rx (invInt.const_mul m) (gc.intervalIntegrable r x) (fun z hz=>by
    change m*z⁻¹≤z^3*F z; rw [←div_eq_mul_inv,div_le_iff₀ (rp.trans_le hz.1)]
    exact (h z hz.1).trans_eq (by ring))
  rw [intervalIntegral.integral_const_mul,integral_inv e,Real.log_div (rp.trans_le rx).ne' rp.ne'] at mono
  have add:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (gc.intervalIntegrable 1 r) (gc.intervalIntegrable r x)
  change _≤(∫z in (1:ℝ)..x,g z)-∫z in (1:ℝ)..r,g z
  linarith only [mono,add]

theorem eventual_third_floor {F : ℝ→ℝ} (f : Continuous F) {C a : ℝ}
    (tail : Tendsto (fun x:ℝ=>x^4*F x) atTop (𝓝 C)) (low : a<C) :
    ∀ᶠ x:ℝ in atTop,a<thirdCut F x/Real.log x := by
  obtain ⟨m,am,mc⟩:=exists_between low
  obtain ⟨R,hr⟩:=eventually_atTop.mp ((tendsto_order.mp tail).1 m mc)
  let r:=max 1 R; have rp:0<r := zero_lt_one.trans_le (le_max_left ..)
  let b:=thirdCut F r-m*Real.log r
  have small:Tendsto (fun x:ℝ=>m+b/Real.log x) atTop (𝓝 m) := by
    simpa using (Filter.Tendsto.div_atTop (tendsto_const_nhds (x:=b)) Real.tendsto_log_atTop).const_add m
  filter_upwards [eventually_ge_atTop r,eventually_gt_atTop (1:ℝ),(tendsto_order.mp small).1 a am] with x rx xp h
  apply h.trans_le; rw [le_div_iff₀ (Real.log_pos xp)]
  have bnd:=third_floor f rp (fun z hz=>(hr z ((le_max_right ..).trans hz)).le) rx
  rw [add_mul,div_mul_cancel₀ b (Real.log_pos xp).ne']; unfold b; linarith only [bnd]

/-- The cutoff-independent logarithmic coefficient. This is a genuine
limit for arbitrary continuous F with the indicated tail, without
assuming absolute integrability of the cubic moment. -/
theorem logarithmic_third {F : ℝ→ℝ} (f : Continuous F) {C : ℝ}
    (tail : Tendsto (fun x:ℝ=>x^4*F x) atTop (𝓝 C)) :
    Tendsto (fun x:ℝ=>thirdCut F x/Real.log x) atTop (𝓝 C) := by
  apply tendsto_order.mpr; constructor
  · exact fun a h=>eventual_third_floor f tail h
  · intro a h
    have t:Tendsto (fun x:ℝ=>x^4*(-F x)) atTop (𝓝 (-C)) := by simpa only [mul_neg] using tail.neg
    filter_upwards [eventual_third_floor f.neg t (neg_lt_neg h)] with x p
    change -a<thirdCut (fun t:ℝ=> -F t) x/Real.log x at p
    rw [third_cut_negative,neg_div] at p; exact neg_lt_neg_iff.mp p

/-- A nonzero logarithmic coefficient excludes an ordinary absolute
third moment even on the single positive-frequency half-line. -/
theorem third_not_integrable {F : ℝ→ℝ} (f : Continuous F) {C : ℝ} (cn : C≠0)
    (tail : Tendsto (fun x:ℝ=>x^4*F x) atTop (𝓝 C)) :
    ¬IntegrableOn (fun x:ℝ=>x^3*F x) (Ioi (1:ℝ)) := by
  intro I
  have lim:=intervalIntegral_tendsto_integral_Ioi 1 I (tendsto_id (α:=ℝ))
  have zero:Tendsto (fun x:ℝ=>thirdCut F x/Real.log x) atTop (𝓝 0) := lim.div_atTop Real.tendsto_log_atTop
  exact cn (tendsto_nhds_unique (logarithmic_third f tail) zero)

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet.Moment
