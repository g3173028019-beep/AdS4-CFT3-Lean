import AdS4CFT3.HydroDensityExceptional
import AdS4CFT3.HydroResonantResponse
import AdS4CFT3.HydroDensityPeakProfiles

/-!
# Physical real-frequency cuts of the charged RN density correlator

In horizon units set s = −iω. `electric` is the *sourced* RN answer, not
a retarded oscillator postulate. Zero-temperature and zero-charge endpoints
are excluded because the starting Volterra charts require 0 < a = Q² < 3.
The two-scale limit near sound is evaluated at either signed velocity c.
-/
noncomputable section
set_option maxHeartbeats 600000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral
open Charge Sound

def lap (ω : ℝ) : ℂ := -Complex.I * (ω : ℂ)

@[simp] theorem lap_re (ω : ℝ) : (lap ω).re = 0 := by simp [lap]
@[simp] theorem lap_im (ω : ℝ) : (lap ω).im = -ω := by simp [lap]

def electric {a : ℝ} (h : 0 < a) (ha : a < 3) (ν : ℂ) (q ω : ℝ) : ℂ :=
  Density.ret ha ν (Charge.Iso.pp h ha ((q : ℂ)^2, lap ω))

theorem real_qsq :
    Tendsto (fun q : ℝ => (q : ℂ)^2) (𝓝[≠]0) (𝓝[≠](0 : ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have t := (Complex.continuous_ofReal.tendsto (0 : ℝ)).pow 2
    simpa only [Complex.ofReal_zero, zero_pow (by decide : 2 ≠ 0)] using
      t.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  · filter_upwards [self_mem_nhdsWithin (s := ({0}ᶜ : Set ℝ))] with q h
    exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (show q ≠ 0 from h))

theorem real_pair (u : ℝ) :
    Tendsto (fun q : ℝ => ((q : ℂ), lap u)) (𝓝[≠]0) (Density.near (lap u)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have t : Tendsto (fun q : ℝ => (q : ℂ)) (𝓝[≠]0) (𝓝 0) := by
      simpa only [Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left
          (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    exact t.prodMk_nhds tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin (s := ({0}ᶜ : Set ℝ))] with q h
    exact Complex.ofReal_ne_zero.mpr (show q ≠ 0 from h)

theorem electric_shape (a : ℝ) {ν : ℂ} (nn : ν ≠ 0) (D V : ℂ) :
    -(Density.shape a ν (0,1) D V).2 = (DC.b a : ℂ) * D - V := by
  unfold Density.shape Sound.lin
  dsimp only
  field_simp [nn] <;> ring

lemma positive_damping_off_axis {g : ℝ} (hg : 0 < g) (u : ℝ) :
    lap u + (g : ℂ) ≠ 0 := by
  intro e
  have re := congrArg Complex.re e
  simpa [hg.ne'] using re

/-- The finite regular sound background is retained in the diffusive
response; dropping it would give an incorrect static susceptibility. -/
theorem heat_rn_retarded {a : ℝ} (h : 0 < a) (ha : a < 3)
    {ν : ℂ} (nn : ν ≠ 0) (u : ℝ) :
    Tendsto (fun q : ℝ => electric h ha ν q (q^2*u)) (𝓝[≠]0)
      (𝓝 (2*(DC.b a : ℂ) + (DC.h a : ℂ)^2 / ((dc a : ℂ) - I*(u : ℂ)))) := by
  have seed := (Density.all_diffusive_frequencies h ha
    (positive_damping_off_axis (dcp h) u) nn ((0,1) : E)).1
  have row := ((continuous_snd.tendsto _).comp (seed.comp real_qsq)).neg
  rw [electric_shape _ nn] at row
  have val : (DC.b a : ℂ) * 2 - (-(DC.h a : ℂ)^2 / (lap u + (dc a : ℂ))) =
      2*(DC.b a : ℂ)+(DC.h a : ℂ)^2 / ((dc a : ℂ)-I*(u : ℂ)) := by
    rw [show lap u + (dc a : ℂ) = (dc a : ℂ) - I*(u : ℂ) by unfold lap; ring]
    ring
  rw [val] at row
  apply row.congr
  intro q
  have path : Density.dif (lap u) ((q : ℂ)^2) = ((q : ℂ)^2, lap (q^2*u)) := by
    apply Prod.ext
    · rfl
    · change (q : ℂ)^2 * lap u = lap (q^2*u)
      unfold lap; push_cast; ring
  change -(Sound.drive ha ν (Charge.Iso.pp h ha (Density.dif (lap u) ((q : ℂ)^2))) (0,1)).2 =
    electric h ha ν q (q^2*u)
  rw [path]
  rfl

/-- Exact limiting absorptive part of the sourced density response at
ω = q²u. The numerator vanishes linearly at u=0. -/
theorem heat_rn_absorption {a : ℝ} (h : 0 < a) (ha : a < 3)
    {ν : ℂ} (nn : ν ≠ 0) (u : ℝ) :
    Tendsto (fun q : ℝ => (electric h ha ν q (q^2*u)).im) (𝓝[≠]0)
      (𝓝 ((DC.h a)^2*u / ((dc a)^2+u^2))) := by
  have t := Complex.continuous_im.continuousAt.tendsto.comp (heat_rn_retarded h ha nn u)
  simpa [Function.comp_def,Complex.add_im, Complex.mul_im, im_heat_kernel] using t

lemma acoustic_characteristic {c : ℝ} (hc : c^2 = 1/2) :
    (lap c)^2 + 1/2 = 0 := by
  apply Complex.ext
  · simp [lap, pow_two, Complex.mul_re]; nlinarith
  · simp [lap, pow_two, Complex.mul_im]

/-- The frequency includes the detuning on the order q²; the limits at
fixed ω/q away from sound cannot replace this second blow-up. -/
theorem sound_rn_retarded {a : ℝ} (h : 0 < a) (ha : a < 3)
    {ν : ℂ} (nn : ν ≠ 0) {c : ℝ} (hc : c^2 = 1/2) (u : ℝ) :
    Tendsto (fun q : ℝ => (q : ℂ)*electric h ha ν q (q*(c+q*u))) (𝓝[≠]0)
      (𝓝 (I*(DC.b a : ℂ)*(c : ℂ) / ((Density.gam a : ℂ)-I*(u : ℂ)))) := by
  have t := (Density.resolved_sound h ha (acoustic_characteristic hc)
    (positive_damping_off_axis (Density.damping h) u) nn).comp (real_pair u)
  have val : -(DC.b a : ℂ)*lap c/(lap u+(Density.gam a : ℂ)) =
      I*(DC.b a : ℂ)*(c : ℂ)/((Density.gam a : ℂ)-I*(u : ℂ)) := by
    rw [show lap u+(Density.gam a : ℂ)=(Density.gam a : ℂ)-I*(u : ℂ) by unfold lap; ring]
    unfold lap
    ring
  rw [val] at t
  apply t.congr
  intro q
  have e : Density.inner (lap c) ((q : ℂ),lap u) = ((q : ℂ)^2, lap (q*(c+q*u))) := by
    apply Prod.ext
    · rfl
    · change (q : ℂ) * (lap c + (q : ℂ)*lap u) = lap (q*(c+q*u))
      unfold lap; push_cast; ring
  change (q : ℂ)*Density.ret ha ν (Charge.Iso.pp h ha
    (Density.inner (lap c) ((q : ℂ),lap u))) = _
  rw [e]
  rfl

/-- `q Im χ` changes sign between the two acoustic centers. The full
unsymmetrized thermal density, in contrast, will be positive on both. -/
theorem sound_rn_absorption {a : ℝ} (h : 0 < a) (ha : a < 3)
    {ν : ℂ} (nn : ν ≠ 0) {c : ℝ} (hc : c^2 = 1/2) (u : ℝ) :
    Tendsto (fun q : ℝ => q*(electric h ha ν q (q*(c+q*u))).im)
      (𝓝[≠]0) (𝓝 (DC.b a*c*Density.gam a/((Density.gam a)^2+u^2))) := by
  have t := Complex.continuous_im.continuousAt.tendsto.comp (sound_rn_retarded h ha nn hc u)
  simpa only [Function.comp_def, im_sound_kernel, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using t

end AdS4CFT3.Planar.Hydro.Spectral
