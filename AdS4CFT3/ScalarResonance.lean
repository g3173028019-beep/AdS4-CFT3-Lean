import AdS4CFT3.ScalarSymbol
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The *dimensionally regulated* Δ↑5/2 endpoint. The pole and change of local
counterterm are consequences of the actual supercritical response proved in
ScalarSymbol. This module does not identify dimensional and radial cutoffs. -/
namespace AdS4CFT3.Scalar
open AdS4CFT3.CFT Real MeasureTheory Filter Set
open scoped Topology
noncomputable section

/-- The canonical Fourier amplitude in w=|k|²/4. -/
def canonicalFamily (s w : ℝ) : ℝ := -2*(Gamma (1-s)/Gamma s)*w^s

theorem canonicalFamily_matches {s : ℝ} (hs : 0<s) (ξ : E3) :
    2*s*spectralResponse s ξ=canonicalFamily s (π^2*‖ξ‖^2) := by
  unfold spectralResponse canonicalFamily; field_simp [hs.ne']

private theorem gamma_ratio_residue :
    Tendsto (fun s : ℝ => (1-s)*Gamma (1-s)/Gamma s) (𝓝[<] 1) (𝓝 1) := by
  have hc : ContinuousAt Gamma (1:ℝ) := (Real.differentiableAt_Gamma (by intro n; linarith [Nat.cast_nonneg (α:=ℝ) n])).continuousAt
  have harg : Tendsto (fun s : ℝ => 1-s+1) (𝓝[<] 1) (𝓝 1) := by
    have h : Continuous (fun s:ℝ => 1-s+1) := by fun_prop
    simpa only [sub_self,zero_add] using h.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a:=(1:ℝ)) (s:=Iio 1))
  have H := (hc.tendsto.comp harg).div (hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1))) (by simp)
  change Tendsto (fun s : ℝ => Gamma (1-s+1)/Gamma s) (𝓝[<] 1) (𝓝 (Gamma 1/Gamma 1)) at H
  rw [Gamma_one,div_one] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Gamma_add_one (sub_ne_zero.mpr (ne_of_gt (show s<1 from hs)))]

/-- Pole residue in (1−s), i.e. the local polynomial −|k|²/2 in physical momentum. -/
theorem resonant_pole {w : ℝ} (hw : 0<w) :
    Tendsto (fun s : ℝ => (1-s)*canonicalFamily s w) (𝓝[<] 1) (𝓝 (-2*w)) := by
  have hpow : Tendsto (fun s : ℝ => w^s) (𝓝[<] 1) (𝓝 w) := by
    simpa only [id_eq,Real.rpow_one] using ((hasDerivAt_id (1:ℝ)).const_rpow hw).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Iio 1))
  have H := ((gamma_ratio_residue.const_mul (-2)).mul hpow)
  simpa only [mul_one] using H.congr (fun s => by unfold canonicalFamily; ring)

/-- A scheme can remove the local |k|² term by making the amplitude vanish at
a chosen positive reference w₀. The remaining log is not a local polynomial. -/
def logResponse (w w₀ : ℝ) := 2*w*log (w/w₀)

theorem resonant_subtracted_limit {w w₀ : ℝ} (hw : 0<w) (h₀ : 0<w₀) :
    Tendsto (fun s : ℝ => canonicalFamily s w-(w/w₀)*canonicalFamily s w₀)
      (𝓝[<] 1) (𝓝 (logResponse w w₀)) := by
  let L := fun s : ℝ => w^s-(w/w₀)*w₀^s
  have h0 : L 1=0 := by dsimp [L]; rw [rpow_one,rpow_one]; field_simp; ring
  have hL : HasDerivAt L (w*log (w/w₀)) 1 := by
    apply (((hasDerivAt_id (1:ℝ)).const_rpow hw).sub (((hasDerivAt_id (1:ℝ)).const_rpow h₀).const_mul (w/w₀))).congr_deriv
    simp only [id_eq,mul_one,rpow_one,Real.log_div hw.ne' h₀.ne']; field_simp
  have hD : Tendsto (fun s : ℝ => L s/(s-1)) (𝓝[<] 1) (𝓝 (w*log (w/w₀))) := by
    apply (hL.tendsto_slope.mono_left (nhdsLT_le_nhdsNE 1)).congr
    intro r; rw [slope_def_field,h0,sub_zero]
  have H := (gamma_ratio_residue.const_mul 2).mul hD
  have H' : Tendsto (fun s : ℝ => (2*((1-s)*Gamma (1-s)/Gamma s))*(L s/(s-1))) (𝓝[<] 1) (𝓝 (logResponse w w₀)) := by
    simpa [logResponse,mul_assoc] using H
  apply H'.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hsn : s-1≠0 := sub_ne_zero.mpr (ne_of_lt (show s<1 from hs))
  unfold canonicalFamily L
  field_simp [hsn]; ring

/-- The reference-scale change is purely local in momentum space. -/
theorem logResponse_change_scale {w a b : ℝ} (hw : 0<w) (ha : 0<a) (hb : 0<b) :
    logResponse w a-logResponse w b=2*w*log (b/a) := by
  unfold logResponse; rw [Real.log_div hw.ne' ha.ne', Real.log_div hw.ne' hb.ne', Real.log_div hb.ne' ha.ne']; ring

#print axioms resonant_pole
#print axioms resonant_subtracted_limit
end
end AdS4CFT3.Scalar
