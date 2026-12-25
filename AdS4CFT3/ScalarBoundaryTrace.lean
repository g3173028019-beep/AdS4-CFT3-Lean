import AdS4CFT3.CFT
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The scalar bulk-to-boundary kernel as a normalized approximate identity.
This statement uses exactly the CFT module's Euclidean kernel, not a new toy
kernel. No assumption about a quantum path integral enters. -/
namespace AdS4CFT3.Scalar
open AdS4CFT3.CFT MeasureTheory Filter Bornology
open scoped Topology
noncomputable section

def kernelShape (d : ℝ) (v : E3) : ℝ := (1+‖v‖^2)^(-d)
def kernelMass (d : ℝ) : ℝ := ∫ v : E3, kernelShape d v
def unitShape (d : ℝ) (v : E3) : ℝ := kernelShape d v / kernelMass d

private theorem rank_E3 : Module.finrank ℝ E3 = 3 := by simp [E3]

theorem kernelShape_integrable {d : ℝ} (hd : 3/2 < d) : Integrable (kernelShape d) := by
  have hr : (Module.finrank ℝ E3 : ℝ) < 2*d := by rw [rank_E3]; norm_num; linarith
  have h := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure E3)) hr
  change Integrable (fun v : E3 => (1+‖v‖^2)^(-d))
  rwa [show -(2*d)/2 = -d by ring] at h

theorem kernelMass_pos {d : ℝ} (hd : 3/2 < d) : 0 < kernelMass d := by
  have hpos (v : E3) : 0 < kernelShape d v := Real.rpow_pos_of_pos (by positivity) _
  have hc : Continuous (kernelShape d) := by
    change Continuous (fun v : E3 => (1+‖v‖^2)^(-d))
    exact (continuous_const.add (continuous_norm.pow 2)).rpow_const (fun v => Or.inl (show (1 : ℝ)+‖v‖^2 ≠ 0 by positivity))
  exact integral_pos_of_integrable_nonneg_ne_zero hc (kernelShape_integrable hd)
    (fun v => (hpos v).le) (hpos 0).ne'

theorem unitShape_integral {d : ℝ} (hd : 3/2 < d) : (∫ v : E3, unitShape d v) = 1 := by
  simp only [unitShape, integral_div]
  exact div_self (kernelMass_pos hd).ne'

/-- The correctly rescaled kernel density for a boundary source. -/
def boundaryPeak (d z : ℝ) (x y : E3) : ℝ :=
  z^(d-3) * scalarBulkKernel d z x y / kernelMass d

/-- Exact scale/translation identity, valid before taking z→0. -/
theorem boundaryPeak_dilation (d : ℝ) {z : ℝ} (hz : 0 < z) (x y : E3) :
    boundaryPeak d z x y = (z⁻¹)^3*unitShape d (z⁻¹ • (x-y)) := by
  let r := ‖x-y‖
  have hab : z / (r^2+z^2) = z⁻¹*(1+(z⁻¹*r)^2)⁻¹ := by
    have h1 : 0 < r^2+z^2 := by positivity
    have h2 : 0 < 1+(z⁻¹*r)^2 := by positivity
    field_simp
    ring
  have hscale : z^(d-3) * (z⁻¹)^d = (z⁻¹)^3 := by
    rw [←Real.rpow_neg_eq_inv_rpow, ←Real.rpow_add hz,
      show d-3 + -d = -(3:ℝ) by ring, Real.rpow_neg hz.le]
    norm_num
  have hs : 0 ≤ 1+(z⁻¹*r)^2 := by positivity
  unfold boundaryPeak unitShape kernelShape
  rw [scalarBulkKernel_formula d hz, dist_eq_norm, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hz)]
  change z^(d-3)*(z/(r^2+z^2))^d/kernelMass d =
      (z⁻¹)^3*((1+(z⁻¹*r)^2)^(-d)/kernelMass d)
  rw [hab, Real.mul_rpow (inv_nonneg.mpr hz.le) (inv_nonneg.mpr hs),
    ←mul_assoc, hscale, ←Real.rpow_neg_eq_inv_rpow]
  ring

/-- The density has exactly unit mass at every strictly positive depth. -/
theorem boundaryPeak_integral {d z : ℝ} (hd : 3/2 < d) (hz : 0 < z) (x : E3) :
    (∫ y : E3, boundaryPeak d z x y) = 1 := by
  simp_rw [boundaryPeak_dilation d hz]
  rw [integral_const_mul,
    integral_sub_left_eq_self (fun y : E3 => unitShape d (z⁻¹ • y)) volume x,
    Measure.integral_comp_inv_smul_of_nonneg volume (unitShape d) hz.le, rank_E3,
    unitShape_integral hd]
  simp [hz.ne', smul_eq_mul]

private theorem unitShape_tail {d : ℝ} (hd : 3/2 < d) :
    Tendsto (fun v : E3 => ‖v‖^(Module.finrank ℝ E3) * unitShape d v)
      (cobounded E3) (𝓝 0) := by
  have hnorm : Tendsto (fun v : E3 => ‖v‖) (cobounded E3) atTop := tendsto_norm_cobounded_atTop
  have ht : Tendsto (fun v : E3 => ‖v‖ ^ (-(2*d-3))) (cobounded E3) (𝓝 0) :=
    (tendsto_rpow_neg_atTop (show 0 < 2*d-3 by linarith)).comp hnorm
  have hraw : Tendsto (fun v : E3 => ‖v‖^3 * kernelShape d v) (cobounded E3) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall (fun v => mul_nonneg (by positivity)
      (Real.rpow_nonneg (by positivity) _))) ?_ ht
    filter_upwards [hnorm.eventually_gt_atTop 0] with v hv
    have hle := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hv) (show ‖v‖^2 ≤ 1+‖v‖^2 by linarith)
      (show -d ≤ 0 by linarith)
    calc
      _ ≤ ‖v‖^3 * (‖v‖^2)^(-d) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ‖v‖^(3:ℝ)*‖v‖^((2:ℝ)*(-d)) := by rw [Real.rpow_mul hv.le]; norm_num
      _ = _ := by rw [←Real.rpow_add hv]; congr 1; ring
  rw [rank_E3]
  have h := hraw.div_const (kernelMass d)
  simpa only [unitShape, mul_div_assoc, zero_div] using h

/-- Distributional source condition, in a form stronger than testing
against compactly supported smooth functions: every L¹ source continuous at
the chosen point is reconstructed there by the normalized bulk kernel. -/
theorem boundary_source_recovered {d : ℝ} (hd : 3/2 < d) {f : E3 → ℝ} {x : E3}
    (hf : Integrable f) (hfx : ContinuousAt f x) :
    Tendsto (fun z : ℝ => ∫ y : E3, boundaryPeak d z x y * f y)
      (𝓝[>] 0) (𝓝 (f x)) := by
  have hn (v : E3) : 0 ≤ unitShape d v :=
    div_nonneg (Real.rpow_nonneg (by positivity) _) (kernelMass_pos hd).le
  have h := tendsto_integral_comp_smul_smul_of_integrable' hn (unitShape_integral hd)
    (unitShape_tail hd) hf hfx
  refine (h.comp tendsto_inv_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  simp only [Function.comp_apply, boundaryPeak_dilation d (show 0 < z from hz), rank_E3, smul_eq_mul]

#print axioms boundaryPeak_integral
#print axioms boundary_source_recovered
end
end AdS4CFT3.Scalar
