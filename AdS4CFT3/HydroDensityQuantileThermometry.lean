import AdS4CFT3.HydroDensityResolvedDetectors

/-!
# Estimating the charged state from area quantiles, without peak-height fits

Instrumental maxima can be unstable under L¹ perturbations. Instead use
the symmetric detuning radius containing a fixed fraction of each observed
peak. Positivity gives monotonicity of the cumulative area; continuity and
strict growth of the limiting arctangent establish consistency of all
approximate quantile estimators, even when finite-q data have plateaus.
The ratio of the two area medians then determines the RN charge parameter.
-/
noncomputable section
open Real Complex Filter MeasureTheory Set
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.Spectral

/-- Symmetric-window mass is monotone in the detector's radius, including
radii exceeding the fixed instrument bandwidth. No smoothness is needed. -/
theorem Windows.peak_mono {Ω q : ℝ} {S : ℝ → ℝ → ℝ} (z : ℝ)
    (I : IntegrableOn (S q) (band Ω)) (nn : ∀ ω, 0≤S q ω) :
    Monotone (peak Ω S q z) := by
  intro u v uv
  have w : window q z u ⊆ window q z v := by
    have le := mul_le_mul_of_nonneg_left uv (sq_nonneg q)
    intro ω m
    exact ⟨(sub_le_sub_left le _).trans_lt m.1,m.2.trans (add_le_add_right le _)⟩
  exact setIntegral_mono_set (cut_integrable.mpr I).integrableOn
    (ae_of_all _ (fun ω => indicator_nonneg (fun ω _ => nn ω) ω)) (ae_of_all _ (fun _ m => w m))

/-- Proposed quantile measurement, expressed entirely in measured areas.
No peak amplitude, temperature, or line width occurs in the detector
calibration. The inner cutoff grows at the canonical isolation scale. -/
def fractionReadout (Ω : ℝ) (S : ℝ → ℝ → ℝ) (q z radius : ℝ) : ℝ :=
  Windows.peak Ω S q z radius / Windows.peak Ω S q z (isolator q)

namespace Run
variable {β h b d γ c Ω : ℝ} {χ : ℝ → ℝ → ℂ} {S B : ℝ → ℝ → ℝ} {q : ℕ → ℝ}
variable (E : Run β h b d γ c χ S B q) (Ωp : 0<Ω)
  (is : ∀ n, IntegrableOn (S (q n)) (band Ω))
  (full : Tendsto (fun n => irWeight Ω S (q n)) atTop (𝓝 (modeMass β h b d)))
include E Ωp is full

theorem isolated_peak (e : Branch) :
    Tendsto (fun n => Windows.peak Ω S (q n) (e.speed c) (isolator (q n))) atTop
      (𝓝 (π*e.amplitude β h b d)) := by
  obtain ⟨t,g,N⟩ := canonical_isolator E.positive_momentum E.long_wave
  obtain ⟨l,z,r⟩ := E.peak_allocation Ωp t g N is full
  have raw : Tendsto (fun n => rawPeak S (q n) (e.speed c) (isolator (q n))) atTop
      (𝓝 (π*e.amplitude β h b d)) := by cases e <;> assumption
  exact raw.congr' ((Windows.eventually_unclipped (c:=e.speed c) Ωp E.long_wave N S).mono fun _ h => h.symm)

theorem fixed_cutoff (e : Branch) {m : ℝ} (mp : 0≤m) :
    Tendsto (fun n => Windows.peak Ω S (q n) (e.speed c) m) atTop
      (𝓝 (2*e.amplitude β h b d*Real.arctan (m/e.width d γ))) := by
  have wp := e.width_positive E.dp E.gp
  have A := E.finite_width_measurement Ωp is full e (div_nonneg mp wp.le)
  rw [div_mul_cancel₀ m wp.ne'] at A
  have n : Tendsto (fun k => q k*m) atTop (𝓝 0) := by simpa using E.long_wave.mul_const m
  exact A.congr' ((Windows.eventually_unclipped (c:=e.speed c) Ωp E.long_wave n S).mono fun _ h => h.symm)

/-- Even approximate empirical quantiles are consistent: if the measured
fraction tends to 2 atan(k)/π, the measured radius tends to k times
the intrinsic width. No uniqueness of a finite-q median is assumed. -/
theorem quantile_radius (e : Branch) (az : 0<e.amplitude β h b d) {k : ℝ} (kp : 0<k)
    (r : ℕ → ℝ) (rp : ∀ n, 0≤r n)
    (readout : Tendsto (fun n => fractionReadout Ω S (q n) (e.speed c) (r n)) atTop
      (𝓝 ((2/π)*Real.arctan k))) :
    Tendsto r atTop (𝓝 (k*e.width d γ)) := by
  let A := e.amplitude β h b d
  let w := e.width d γ
  let z := e.speed c
  have wp : 0<w := e.width_positive E.dp E.gp
  have total := E.isolated_peak Ωp is full e
  have den : ∀ᶠ n in atTop, Windows.peak Ω S (q n) z (isolator (q n)) ≠ 0 :=
    total.eventually_ne (mul_pos Real.pi_pos az).ne'
  have x := readout.mul total
  have val : (2/π)*Real.arctan k*(π*A) = 2*A*Real.arctan k := by
    field_simp [Real.pi_ne_zero]
  change Tendsto _ atTop (𝓝 ((2/π)*Real.arctan k*(π*A))) at x
  rw [val] at x
  have mid : Tendsto (fun n => Windows.peak Ω S (q n) z (r n)) atTop
      (𝓝 (2*A*Real.arctan k)) := by
    apply x.congr'
    filter_upwards [den] with n nz
    exact div_mul_cancel₀ _ nz
  have mono n := Windows.peak_mono z (is n) (E.spectral_positive n)
  apply tendsto_order.mpr
  constructor
  · intro u ul
    by_cases un : 0≤u
    · have lo := E.fixed_cutoff Ωp is full e un
      have less : 2*A*Real.arctan (u/w) < 2*A*Real.arctan k :=
        mul_lt_mul_of_pos_left (Real.arctan_strictMono ((div_lt_iff₀ wp).mpr ul)) (by dsimp [A]; positivity)
      filter_upwards [lo.eventually_lt mid less] with n lt
      exact lt_of_not_ge fun h => (not_lt_of_ge (mono n h)) lt
    · exact Eventually.of_forall (fun n => (lt_of_not_ge un).trans_le (rp n))
  · intro u ul
    have un : 0≤u := (mul_pos kp wp).le.trans ul.le
    have hi := E.fixed_cutoff Ωp is full e un
    have more : 2*A*Real.arctan k < 2*A*Real.arctan (u/w) :=
      mul_lt_mul_of_pos_left (Real.arctan_strictMono ((lt_div_iff₀ wp).mpr ul)) (by dsimp [A]; positivity)
    filter_upwards [mid.eventually_lt hi more] with n lt
    exact lt_of_not_ge fun h => (not_lt_of_ge (mono n h)) lt

/-- The symmetric area median measures the half-width. Unlike direct
measurement of the maximal peak height, this conclusion is stable under
all L¹-small noise of the type controlled by the transport theorem. -/
theorem measured_half_width (e : Branch) (az : 0<e.amplitude β h b d)
    (r : ℕ → ℝ) (rp : ∀ n, 0≤r n)
    (readout : Tendsto (fun n => fractionReadout Ω S (q n) (e.speed c) (r n)) atTop
      (𝓝 (1/2))) :
    Tendsto r atTop (𝓝 (e.width d γ)) := by
  have iden : (2/π)*Real.arctan 1 = 1/2 := by rw [Real.arctan_one]; field_simp [Real.pi_ne_zero]; norm_num
  have t := E.quantile_radius Ωp is full e az (k:=1) (by norm_num) r rp (iden.symm ▸ readout)
  simpa only [one_mul] using t

end Run

namespace RN
/-- Charge calibration independent of the overall spectral intensity and
of β. The sideband and central linewidths respond differently to charge. -/
theorem charge_from_widths {a : ℝ} (ap : 0<a) :
    diffWidth a/(2*soundWidth a)-3=a := by
  unfold diffWidth soundWidth
  field_simp [show 1+a≠0 by positivity]; ring

theorem width_ratio_band {a : ℝ} (ap : 0<a) (hot : a<3) :
    6<diffWidth a/soundWidth a ∧ diffWidth a/soundWidth a<12 := by
  have h := charge_from_widths ap
  have denom := sound_width_pos ap
  have e : diffWidth a/soundWidth a=2*(3+a) := by
    field_simp [denom.ne'] at h ⊢; linarith
  rw [e]; constructor <;> linarith

/-- Nontrivial closure between a *weight ratio* and a *width ratio*.
Eliminating the black-brane charge parameter gives a one-variable test
for experimental spectra; changing their absolute calibration cannot
repair a failed test. -/
theorem weight_width_identity {a : ℝ} (ap : 0<a) :
    let R := diffWidth a/soundWidth a
    LP a=(12-R)^2/(8*R*(R-6)) := by
  have w := sound_width_pos ap
  have x := charge_from_widths ap
  have e : diffWidth a/soundWidth a = 2*(3+a) := by
    field_simp [w.ne'] at x ⊢; linarith
  dsimp only
  rw [e,show 2*(3+a)-6=2*a by ring]; unfold LP; field_simp [ap.ne',show 3+a≠0 by positivity]; ring

/-- Given two measured area-median tracks and the usual static budget,
the horizon parameter a=Q² is consistently estimated without fitting a
peak height or using the system's temperature. -/
theorem charge_from_measured_medians {a β c Ω : ℝ} (ap : 0<a) (hot : a<3)
    {χ : ℝ → ℝ → ℂ} {S B : ℝ → ℝ → ℝ} {q : ℕ → ℝ}
    (E : Run β (horizonOverlap a) (soundWeight a) (diffWidth a) (soundWidth a) c χ S B q)
    (Ωp : 0<Ω) (is : ∀ n, IntegrableOn (S (q n)) (band Ω))
    (full : Tendsto (fun n => irWeight Ω S (q n)) atTop
      (𝓝 (modeMass β (horizonOverlap a) (soundWeight a) (diffWidth a))))
    (r₀ rs : ℕ → ℝ) (rp : ∀ n, 0≤r₀ n) (sp : ∀ n, 0≤rs n)
    (central : Tendsto (fun n => fractionReadout Ω S (q n) 0 (r₀ n)) atTop (𝓝 (1/2)))
    (side : Tendsto (fun n => fractionReadout Ω S (q n) c (rs n)) atTop (𝓝 (1/2))) :
    Tendsto (fun n => r₀ n/(2*rs n)-3) atTop (𝓝 a) := by
  have hp : 0<horizonOverlap a := by unfold horizonOverlap; have := sub_pos.mpr hot; positivity
  have bp : 0<soundWeight a := by unfold soundWeight; positivity
  have az : 0<Branch.amplitude β (horizonOverlap a) (soundWeight a) (diffWidth a) .heat := by
    dsimp [Branch.amplitude]; have := E.temperature; have := E.dp; positivity
  have sz : 0<Branch.amplitude β (horizonOverlap a) (soundWeight a) (diffWidth a) .upperSound := by
    dsimp [Branch.amplitude]; have := E.temperature; positivity
  have C : Tendsto r₀ atTop (𝓝 (diffWidth a)) :=
    E.measured_half_width Ωp is full .heat az r₀ rp central
  have P : Tendsto rs atTop (𝓝 (soundWidth a)) :=
    E.measured_half_width Ωp is full .upperSound sz rs sp side
  have out := (C.div (P.const_mul 2) (mul_pos (by norm_num) (sound_width_pos ap)).ne').sub_const 3
  rwa [charge_from_widths ap] at out

end RN
end AdS4CFT3.Planar.Hydro.Spectral
