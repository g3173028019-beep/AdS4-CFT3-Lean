import AdS4CFT3.DiskQESNonradialThreeHalvesPhysicalCutoff
import AdS4CFT3.DiskQESAngularWeakEnergyUnweightedRepresentatives

/-!
# Direct physical-z finite part for a measured weak graph with actual Hardy trace
An actual measured height with uniform t sqrt(t) trace
gives positive bounded inverse-radius rays with the
same trace order. Independently the true weak physical
gradient components give the exact integrable Gram
density, matching the complete Hilbert geometric area.
Therefore the actual measured retained region itself
has the physical-z finite part, without the earlier
ordered approximant/cutoff limit. The graph derivatives
can remain weak, and the conclusion is about its actual
measured finite area, not an added classical smoothness
hypothesis.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic RoughCutoff

theorem actual_uniform_half_log_radius_trace {h : ℝ×ℝ→ℝ} {C : ℝ} (C0 : 0≤C)
    (B : ∀t∈Icc (0:ℝ) 1,∀φ,|h (t,φ)|≤C*t*sqrt t):
    ∀φ,ThreeHalvesTrace (inverseRadiusRay h φ) (exp (-C)) (exp C) (exp C*C) := by
  intro φ
  constructor
  · exact exp_pos _
  · exact ⟨by rw [←exp_zero];exact exp_le_exp.mpr (neg_nonpos.mpr C0),
      by rw [←exp_zero];exact exp_le_exp.mpr C0⟩
  · positivity
  · intro t T
    have A:=B t (Ioc_subset_Icc_self T) φ
    have S:sqrt t≤1:=by simpa using sqrt_le_sqrt T.2
    have V:t*sqrt t≤1:=by simpa using mul_le_mul T.2 S (sqrt_nonneg _) (by norm_num : (0:ℝ)≤1)
    have E:|h (t,φ)|≤C:=A.trans (by nlinarith only [mul_le_mul_of_nonneg_left V C0])
    obtain ⟨L,U⟩:=abs_le.mp E
    unfold inverseRadiusRay
    exact ⟨exp_le_exp.mpr (by linarith),exp_le_exp.mpr (by linarith)⟩
  · intro t T
    have H:=B t (Ioc_subset_Icc_self T) φ
    have S:sqrt t≤1:=by simpa using sqrt_le_sqrt T.2
    have V:t*sqrt t≤1:=by simpa using mul_le_mul T.2 S (sqrt_nonneg _) (by norm_num : (0:ℝ)≤1)
    have E:|h (t,φ)|≤C:=H.trans (by nlinarith only [mul_le_mul_of_nonneg_left V C0])
    have A : |exp (-h (t,φ))-1|≤exp C*|h (t,φ)| := by
      have Xn : -h (t,φ)∈Icc (-C) C := by
        have B:=abs_le.mp E;exact ⟨by linarith only [B.2],by linarith only [B.1]⟩
      have Z : (0:ℝ)∈Icc (-C) C:=⟨neg_nonpos.mpr C0,C0⟩
      have R:=Convex.norm_image_sub_le_of_norm_deriv_le (f:=exp)
        (fun t _=>(hasDerivAt_exp t).differentiableAt)
        (fun t T=>by rw [(hasDerivAt_exp t).deriv,Real.norm_eq_abs,abs_of_pos (exp_pos _)];exact exp_le_exp.mpr T.2)
        (convex_Icc (-C) C) Z Xn
      simpa only [Real.norm_eq_abs,exp_zero,sub_zero,abs_neg] using R
    unfold inverseRadiusRay
    exact (A.trans (mul_le_mul_of_nonneg_left H (exp_nonneg _))).trans_eq (by ring)

theorem actual_weak_unweighted_area_exact (u : DiskEnergyHilbert):
    fullAreaDefect (weakUnweightedR u) (weakUnweightedA u) 1=weakPhysicalAreaDefect u := by
  unfold fullAreaDefect weakPhysicalAreaDefect
  apply integral_congr_ae
  filter_upwards [weak_unweighted_quadratic_exact u,ae_actual_depth] with x X T
  have E:=area_damped T 1 (weakUnweightedR u x) (weakUnweightedA u x)
  rw [E]
  simp only [one_pow,one_mul]
  unfold weakPhysicalAreaDensity
  rw [←X]
  rfl

theorem direct_weak_measured_physical_finite_part {h : ℝ×ℝ→ℝ} (H : Measurable h) (u : DiskEnergyHilbert)
    {C : ℝ} (C0 : 0≤C) (B : ∀t∈Icc (0:ℝ) 1,∀φ,|h (t,φ)|≤C*t*sqrt t):
    Tendsto (fun p:ℝ=>fullPhysicalArea p h (weakUnweightedR u) (weakUnweightedA u)-2*π/p)
      (𝓝[>] (0:ℝ)) (𝓝 (-2*π+weakPhysicalAreaDefect u)) := by
  have L:=actual_nonradial_three_halves_physical_finite_part H (actual_uniform_half_log_radius_trace C0 B)
    (weak_unweighted_quad_integrable u)
  rw [actual_weak_unweighted_area_exact] at L
  exact L

#print axioms direct_weak_measured_physical_finite_part
end AdS4CFT3.DiskQES.Angular
