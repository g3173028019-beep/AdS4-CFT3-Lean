import AdS4CFT3.HydroDensitySpectralWeights
import AdS4CFT3.HydroDensityKuboMean

/-!
# Static dispersion and measured hydrodynamic concentration

A retarded static dispersion relation, when available without a contact
subtraction, is independent information about the full-frequency CFT.
It turns the infrared *lower* bound into convergence of measured weight
on every fixed band. Neither the shape nor the location of spectral
weight outside the three modes is postulated. In particular the bare
all-frequency Wightman mass is not assumed finite.
-/
noncomputable section
open Real Complex Filter Set MeasureTheory
open scoped Topology ENNReal
namespace AdS4CFT3.Planar.Hydro.Spectral

/-- Common measured data for one sequence. No dispersion relation, mass
upper bound, Kubo integrability or conclusion is included. -/
structure Run (β h b d γ c : ℝ) (χ : ℝ → ℝ → ℂ) (S B : ℝ → ℝ → ℝ)
    (q : ℕ → ℝ) : Prop where
  rays : AbsorptiveRays χ h b d γ
  temperature : 0<β
  bp : 0≤b
  dp : 0<d
  gp : 0<γ
  cp : 0<c
  cs : c^2=1/2
  thermal : thermalMeasurement χ β S B
  positive_momentum : ∀ n, 0<q n
  long_wave : Tendsto q atTop (𝓝 0)
  spectral_positive : ∀ n ω, 0 ≤ S (q n) ω

/-- A UV-convergent *unsubtracted* static dispersion relation may be
used only when it actually holds. In particular the physical contact
term must be fixed before invoking this interface. -/
structure StaticDispersion (β : ℝ) (χ : ℝ → ℝ → ℂ)
    (S B : ℝ → ℝ → ℝ) (q : ℕ → ℝ) : Prop where
  pair : ∀ n, ∀ᵐ ω : ℝ, Gibbs.PairAt β ω (S (q n) ω) (B (q n) ω) (χ (q n) ω).im
  integrable : ∀ n, Integrable (fun ω : ℝ => (χ (q n) ω).im/ω)
  zero_freq : ∀ n, (1/π)*(∫ ω : ℝ, (χ (q n) ω).im/ω) = (χ (q n) 0).re

namespace StaticDispersion
variable {β : ℝ} {χ : ℝ → ℝ → ℂ} {S B : ℝ → ℝ → ℝ} {q : ℕ → ℝ}
variable (D : StaticDispersion β χ S B q) (hb : 0<β)
include D hb

theorem weighted_ae (n : ℕ) :
    weigh (Kubo.kernel β) S (q n) =ᵐ[volume] fun ω => (2/β)*((χ (q n) ω).im/ω) := by
  filter_upwards [D.pair n,volume.ae_ne (0:ℝ)] with ω h nn
  exact Kubo.kernel_pair hb nn h

theorem weighted_integrable (n : ℕ) : Integrable (weigh (Kubo.kernel β) S (q n)) :=
  ((D.integrable n).const_mul (2/β)).congr (D.weighted_ae hb n).symm

/-- Static spectral budget in the retarded convention 2 Im χ = S⁺ − S⁻.
The missing isolated frequency has Lebesgue measure zero; a genuine
zero-frequency atom requires a separate measure-level term. -/
theorem finite_momentum (n : ℕ) :
    (∫ ω, weigh (Kubo.kernel β) S (q n) ω) = (2*π/β)*(χ (q n) 0).re := by
  rw [integral_congr_ae (D.weighted_ae hb n),integral_const_mul,← D.zero_freq]
  field_simp [hb.ne',Real.pi_ne_zero]

theorem limiting_budget {χT : ℝ} (T : Tendsto (fun n => (χ (q n) 0).re) atTop (𝓝 χT)) :
    Tendsto (fun n => ∫ ω, weigh (Kubo.kernel β) S (q n) ω) atTop (𝓝 ((2*π/β)*χT)) := by
  simpa only [D.finite_momentum hb] using T.const_mul (2*π/β)

end StaticDispersion

namespace Run
variable {β h b d γ c : ℝ} {χ : ℝ → ℝ → ℂ} {S B : ℝ → ℝ → ℝ} {q : ℕ → ℝ}
variable (E : Run β h b d γ c χ S B q)
include E

/-- Every detector continuous at zero and bounded relative to the thermal
weight converges to its zero-frequency value times the hydrodynamic mass.
Global continuity and integrability of the unweighted density are not
required. The independently available budget is the upper estimate. -/
theorem detector_limit {φ : ℝ → ℝ} (fc : ContinuousAt φ 0)
    {C : ℝ} (Cn : 0 ≤ C) (bound : ∀ ω, |φ ω| ≤ C*Kubo.kernel β ω)
    (iφ : ∀ n, Integrable (weigh φ S (q n)))
    (iw : ∀ n, Integrable (weigh (Kubo.kernel β) S (q n)))
    (budget : Tendsto (fun n => ∫ ω, weigh (Kubo.kernel β) S (q n) ω) atTop
      (𝓝 (modeMass β h b d))) :
    Tendsto (fun n => ∫ ω, weigh φ S (q n) ω) atTop (𝓝 (φ 0*modeMass β h b d)) := by
  let w := Kubo.kernel β
  let D := C+|φ 0|+1
  let v := fun ω => (φ ω-φ 0*w ω)/D
  have Dp : 0<D := by dsimp [D]; positivity
  have wp (ω : ℝ) : 0≤w ω := (Kubo.kernel_positive E.temperature ω).le
  have wc : ContinuousAt w 0 := (Kubo.kernel_continuous E.temperature).continuousAt
  have w₀ : w 0=1 := Kubo.kernel_zero _
  have vc : ContinuousAt v 0 := (fc.sub (wc.const_mul (φ 0))).div_const D
  have v₀ : v 0=0 := by simp [v,w₀]
  have dom (ω : ℝ) : |v ω| ≤ w ω := by
    rw [show |v ω| = |φ ω-φ 0*w ω|/D by simp [v,abs_div,abs_of_pos Dp]]
    apply (div_le_iff₀ Dp).mpr
    calc
      |φ ω-φ 0*w ω| ≤ |φ ω|+|φ 0*w ω| := abs_sub _ _
      _ ≤ C*w ω + |φ 0| * w ω := by rw [abs_mul,abs_of_nonneg (wp ω)]; gcongr; exact bound ω
      _ ≤ w ω*D := by dsimp [D]; nlinarith [wp ω]
  have eq (n : ℕ) : weigh v S (q n) =
      fun ω => (weigh φ S (q n) ω - φ 0*weigh w S (q n) ω)/D := by
    funext ω; unfold weigh v; ring
  have vi (n : ℕ) : Integrable (weigh v S (q n)) := by
    rw [eq n]
    exact ((iφ n).sub ((iw n).const_mul _)).div_const _
  have z := signed_zero_test E.rays E.temperature E.bp E.dp E.gp E.cp E.cs E.thermal
    E.positive_momentum E.long_wave wc w₀ vc v₀ dom E.spectral_positive iw vi budget
  have t := (z.mul_const D).add (budget.const_mul (φ 0))
  simp only [zero_mul,zero_add] at t
  apply t.congr
  intro n
  change (∫ ω, weigh v S (q n) ω)*D+φ 0*(∫ ω, weigh w S (q n) ω)=_
  rw [eq n,integral_div,integral_sub (iφ n) ((iw n).const_mul _),integral_const_mul]
  field_simp [Dp.ne']; dsimp [w]; ring

end Run

def bandDetector (Ω : ℝ) (ω : ℝ) : ℝ := (band Ω).indicator (fun _ => 1) ω

theorem band_detector_at_zero {Ω : ℝ} (Ωp : 0<Ω) : bandDetector Ω 0=1 := by
  simp [bandDetector,band,show -Ω<0 by linarith,Ωp]

theorem band_detector_continuous {Ω : ℝ} (Ωp : 0<Ω) : ContinuousAt (bandDetector Ω) 0 := by
  apply (continuousAt_const (y:=(1:ℝ))).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr Ωp) Ωp] with ω hω
  exact indicator_of_mem (show ω∈band Ω from hω) _

/-- The Kubo weight need not bound 1 globally, but on every detector
band it has a positive minimum. This is why no UV assumption on the
raw Wightman total is necessary. -/
theorem band_detector_dominated {β : ℝ} (hb : 0<β) (Ω : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ ω, |bandDetector Ω ω| ≤ C*Kubo.kernel β ω := by
  obtain ⟨m,mp,low⟩ := (isCompact_Icc (a:=-Ω) (b:=Ω)).exists_forall_le'
    (Kubo.kernel_continuous hb).continuousOn (fun ω _ => Kubo.kernel_positive hb ω)
  refine ⟨m⁻¹,(inv_pos.mpr mp).le,fun ω => ?_⟩
  by_cases hω : ω∈band Ω
  · rw [bandDetector,indicator_of_mem hω,abs_one]
    have L := low ω ⟨hω.1.le,hω.2.le⟩
    calc
      1 = m⁻¹*m := (inv_mul_cancel₀ mp.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left L (inv_pos.mpr mp).le
  · simp only [bandDetector,indicator_of_notMem hω,abs_zero]
    exact mul_nonneg (inv_pos.mpr mp).le (Kubo.kernel_positive hb ω).le

theorem detector_is_cut (Ω q : ℝ) (S : ℝ → ℝ → ℝ) :
    weigh (bandDetector Ω) S q = cut Ω S q := by
  funext ω
  by_cases m : ω∈band Ω <;> simp [weigh,cut,bandDetector,m]

/-- Any fixed positive infrared bandwidth captures the entire static
charge weight in the hydrodynamic limit. This is a theorem about the
actual measured finite-momentum integrals, not the total of three
limiting Lorentzians. The additional global spectral input is explicit. -/
theorem Run.band_limit {β h b d γ c Ω : ℝ} {χ : ℝ → ℝ → ℂ} {S B : ℝ → ℝ → ℝ}
    {q : ℕ → ℝ} (E : Run β h b d γ c χ S B q) (Ωp : 0<Ω)
    (D : StaticDispersion β χ S B q)
    (iS : ∀ n, IntegrableOn (S (q n)) (band Ω)) {χT : ℝ}
    (static_limit : Tendsto (fun n => (χ (q n) 0).re) atTop (𝓝 χT))
    (sum : (2*π/β)*χT = modeMass β h b d) :
    Tendsto (fun n => irWeight Ω S (q n)) atTop (𝓝 ((2*π/β)*χT)) := by
  obtain ⟨C,cp,dom⟩ := band_detector_dominated E.temperature Ω
  have budget := D.limiting_budget E.temperature static_limit
  rw [sum] at budget
  have iφ (n : ℕ) : Integrable (weigh (bandDetector Ω) S (q n)) := by
    rw [detector_is_cut,cut_integrable]; exact iS n
  have lim := E.detector_limit (band_detector_continuous Ωp) cp dom iφ
    (D.weighted_integrable E.temperature) budget
  simpa only [band_detector_at_zero Ωp,one_mul,detector_is_cut,integral_cut,← sum] using lim

end AdS4CFT3.Planar.Hydro.Spectral
