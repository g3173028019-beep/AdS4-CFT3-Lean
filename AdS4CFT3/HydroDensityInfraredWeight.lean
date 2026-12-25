import AdS4CFT3.HydroDensitySpectrumBound

/-!
# Finite-band thermal charge weight in a relativistic CFT

The bare integral of a charge-density Wightman function over **all**
frequencies need not exist. A detector with any fixed open bandwidth
about zero sees at least the same limiting integrated charge weight.
Only local integrability of the ordinary spectral density is needed;
neither a UV cutoff on the physics nor a global KMS assumption is used.
-/
noncomputable section
open Real Complex Filter MeasureTheory Set
open scoped Topology ENNReal
namespace AdS4CFT3.Planar.Hydro.Spectral

def band (Ω : ℝ) : Set ℝ := Ioo (-Ω) Ω

def cut (Ω : ℝ) (S : ℝ → ℝ → ℝ) (q : ℝ) : ℝ → ℝ :=
  (band Ω).indicator (S q)

def irWeight (Ω : ℝ) (S : ℝ → ℝ → ℝ) (q : ℝ) : ℝ :=
  ∫ ω in band Ω, S q ω

/-- A finite bandwidth detector acquires exactly the same KMS data
in an open neighbourhood of the origin. -/
theorem cut_thermal {χ : ℝ → ℝ → ℂ} {β Ω : ℝ} {S B : ℝ → ℝ → ℝ}
    (Ωp : 0<Ω) (H : thermalMeasurement χ β S B) :
    thermalMeasurement χ β (cut Ω S) (cut Ω B) := by
  have at₀ : band Ω ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr Ωp) Ωp
  have snd : Tendsto (Prod.snd : ℝ × ℝ → ℝ) (𝓝 (0,0)) (𝓝 0) :=
    continuous_snd.continuousAt
  filter_upwards [H,snd at₀] with p h m
  simpa only [cut,indicator_of_mem (show p.2 ∈ band Ω from m)] using h

theorem cut_integrable {Ω q : ℝ} {S : ℝ → ℝ → ℝ} :
    Integrable (cut Ω S q) ↔ IntegrableOn (S q) (band Ω) :=
  integrable_indicator_iff measurableSet_Ioo

theorem integral_cut (Ω q : ℝ) (S : ℝ → ℝ → ℝ) :
    (∫ ω, cut Ω S q ω) = irWeight Ω S q :=
  integral_indicator measurableSet_Ioo

private theorem cut_nonnegative {Ω q : ℝ} {S : ℝ → ℝ → ℝ}
    (hp : ∀ ω ∈ band Ω, 0 ≤ S q ω) (ω : ℝ) : 0 ≤ cut Ω S q ω := by
  by_cases m : ω ∈ band Ω
  · simpa [cut,m] using hp ω m
  · simp [cut,m]

/-- The frequency integral is *restricted from the outset*, not after
taking a global limit. Arbitrarily large or nonintegrable ultraviolet
spectral weight is consequently allowed. -/
theorem infrared_mass_lower_bound {χ : ℝ → ℝ → ℂ} {β h b d γ c Ω : ℝ}
    (rays : AbsorptiveRays χ h b d γ) (hb : 0<β) (bp : 0≤b) (dp : 0<d) (gp : 0<γ)
    (cp : 0<c) (cs : c^2=1/2) (Ωp : 0<Ω) {S B : ℝ → ℝ → ℝ}
    (H : thermalMeasurement χ β S B) {q : ℕ → ℝ}
    (qp : ∀ n, 0<q n) (qz : Tendsto q atTop (𝓝 0))
    (iS : ∀ n, IntegrableOn (S (q n)) (band Ω))
    (nS : ∀ n ω, ω ∈ band Ω → 0 ≤ S (q n) ω) :
    ENNReal.ofReal (π*((2/β)*h^2/d)+2*π*((2/β)*b)) ≤
      liminf (fun n => ENNReal.ofReal (irWeight Ω S (q n))) atTop := by
  simpa only [integral_cut] using
    physical_mass_lower_bound rays hb bp dp gp cp cs (cut_thermal Ωp H) qp qz
      (fun n => cut_integrable.mpr (iS n)) (fun n => cut_nonnegative (nS n))

/-- Operational form of the infrared lower bound. For each fixed positive
bandwidth, eventually every sufficiently small momentum in the given
sequence exceeds any nonnegative target strictly below the peak mass. -/
theorem infrared_eventually_above {χ : ℝ → ℝ → ℂ} {β h b d γ c Ω m : ℝ}
    (rays : AbsorptiveRays χ h b d γ) (hb : 0<β) (bp : 0≤b) (dp : 0<d) (gp : 0<γ)
    (cp : 0<c) (cs : c^2=1/2) (Ωp : 0<Ω) {S B : ℝ → ℝ → ℝ}
    (H : thermalMeasurement χ β S B) {q : ℕ → ℝ}
    (qp : ∀ n, 0<q n) (qz : Tendsto q atTop (𝓝 0))
    (iS : ∀ n, IntegrableOn (S (q n)) (band Ω))
    (nS : ∀ n ω, ω ∈ band Ω → 0 ≤ S (q n) ω)
    (mp : 0≤m) (lt : m < π*((2/β)*h^2/d)+2*π*((2/β)*b)) :
    ∀ᶠ n in atTop, m < irWeight Ω S (q n) := by
  have l := infrared_mass_lower_bound rays hb bp dp gp cp cs Ωp H qp qz iS nS
  have lt' : ENNReal.ofReal m < ENNReal.ofReal (π*((2/β)*h^2/d)+2*π*((2/β)*b)) :=
    (ENNReal.ofReal_lt_ofReal_iff (mp.trans_lt lt)).mpr lt
  filter_upwards [eventually_lt_of_lt_liminf (lt'.trans_le l)] with n hn
  exact ENNReal.ofReal_lt_ofReal_iff'.mp hn |>.1

end AdS4CFT3.Planar.Hydro.Spectral
