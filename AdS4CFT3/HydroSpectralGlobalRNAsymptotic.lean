import AdS4CFT3.HydroSpectralGlobalRNUVEstimate
import AdS4CFT3.HydroSpectralGlobalRNPassivity

/-!
# Whole-half-plane large-frequency asymptotics of the actual RN traces

The full normalized radial field approaches one in the sup norm, and its
boundary EF flux divided by s vanishes, uniformly over any path with
Re s≥0 and |s|→∞. In particular the polar Robin trace has no large-|s|
zeros in that entire half plane. We do not assume that absence of a
large-frequency zero excludes finite-complex-frequency poles.
-/
noncomputable section
set_option maxHeartbeats 580000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN

section Limit
variable {ι : Type*} {l : Filter ι} {a : ℝ} (ha : a<3)
    {s : ι → ℂ} (hs : ∀ i, 0≤(s i).re) (large : Tendsto (fun i => ‖s i‖) l atTop)
include hs large

theorem large_field (W : X) :
    Tendsto (fun i => radial ha (hs i) W) l (𝓝 1) ∧
    Tendsto (fun i => current ha (hs i) W 0/s i) l (𝓝 0) := by
  have small := tendsto_inv_atTop_zero.comp large
  have top : Tendsto (fun i => 2*‖W‖/‖s i‖) l (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,div_eq_mul_inv] using small.const_mul (2*‖W‖)
  constructor
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _)
      ((large.eventually_gt_atTop (2*‖W‖)).mono fun i h=>(high_frequency_field ha (hs i) W h).2) top
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ top
    filter_upwards [large.eventually_gt_atTop (2*‖W‖)] with i h
    rw [norm_div]
    exact div_le_div_of_nonneg_right (ultraviolet_traces ha (hs i) W h).2 (norm_nonneg _)

theorem large_axial (k m : ℝ) :
    Tendsto (fun i => source ha k m (hs i)) l (𝓝 1) ∧
    Tendsto (fun i => normal ha k m (hs i)/s i) l (𝓝 (-1)) := by
  let W:=potential a k m
  obtain ⟨F,J⟩ := large_field ha hs large W
  have eval := (ContinuousMap.evalCLM ℂ (DC.clip 0) : X→L[ℂ]ℂ).continuous.continuousAt.tendsto.comp F
  have so : Tendsto (fun i => source ha k m (hs i)) l (𝓝 1) := by
    apply eval.congr
    intro i; exact radial_field ha (hs i) W (u:=0) (by norm_num)
  refine ⟨so,?_⟩
  have nx := J.sub so
  rw [zero_sub] at nx
  apply nx.congr'
  filter_upwards [large.eventually_gt_atTop 0] with i hi
  unfold normal
  rw [sub_div,mul_div_cancel_left₀ _ (norm_pos_iff.mp hi)]

/-- Uniform asymptotics for the *two individually sourced traces*, not a
pointwise large-frequency approximation subsequently divided at a zero. -/
theorem large_robin (k m : ℝ) :
    Tendsto (fun i => robin ha k m (hs i)/(s i)^2) l (𝓝 1) ∧
    Tendsto (fun i => numerator ha k m (hs i)/s i) l (𝓝 (-(k:ℂ))) := by
  obtain ⟨x,j⟩ := large_axial ha hs large k m
  have invs : Tendsto (fun i => (s i)⁻¹) l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Function.comp_def,norm_inv] using tendsto_inv_atTop_zero.comp large)
  have r := ((tendsto_const_nhds (x:=(1:ℂ))).add ((invs.pow 2).const_mul ((k:ℂ)/2))).mul x
  have sub := r.sub ((j.mul invs).const_mul (Optical.B k m:ℂ))
  simp only [zero_pow (by decide : 2≠0),mul_zero,add_zero,mul_one,sub_zero] at sub
  have n := (j.const_mul (k:ℂ)).sub ((x.mul invs).const_mul ((Optical.B k m*k+m:ℝ):ℂ))
  simp only [mul_neg_one,mul_zero,sub_zero] at n
  constructor
  · apply sub.congr'
    filter_upwards [large.eventually_gt_atTop 0] with i h
    change (1+(k:ℂ)/2*((s i)⁻¹)^2)*source ha k m (hs i)-
      (Optical.B k m:ℂ)*(normal ha k m (hs i)/s i*(s i)⁻¹)=robin ha k m (hs i)/(s i)^2
    unfold robin; field_simp [norm_pos_iff.mp h] <;> ring
  · apply n.congr
    intro i; change (k:ℂ)*(normal ha k m (hs i)/s i)-
      ((Optical.B k m*k+m:ℝ):ℂ)*(source ha k m (hs i)*(s i)⁻¹)=numerator ha k m (hs i)/s i
    unfold numerator; ring

theorem no_ultraviolet_robin_zero (k m : ℝ) :
    ∀ᶠ i in l, robin ha k m (hs i)≠0 := by
  have lim := (large_robin ha hs large k m).1
  filter_upwards [lim.eventually_ne (by norm_num : (1:ℂ)≠0)] with i nz
  intro z; rw [z,zero_div] at nz; exact nz rfl

theorem large_master (k m : ℝ) :
    Tendsto (fun i => s i*master ha k m (hs i)) l (𝓝 (-(k:ℂ))) := by
  obtain ⟨e,n⟩ := large_robin ha hs large k m
  have M := n.div e (by norm_num : (1:ℂ)≠0)
  rw [div_one] at M
  apply M.congr'
  filter_upwards [large.eventually_gt_atTop 0,no_ultraviolet_robin_zero ha hs large k m] with i h re
  change (numerator ha k m (hs i)/s i)/(robin ha k m (hs i)/(s i)^2)=s i*master ha k m (hs i)
  unfold master; field_simp [norm_pos_iff.mp h,re]

end Limit

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
