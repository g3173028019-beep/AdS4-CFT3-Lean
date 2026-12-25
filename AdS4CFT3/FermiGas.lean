import AdS4CFT3.FreundRubin
import AdS4CFT3.Gravity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FinCases

/-!
# Semiclassical ABJM Fermi gas: phase-space volume and leading free energy
Primary source: Mariño–Putrov, arXiv:1110.4066, §4.2.
We use the actual non-polynomial classical Hamiltonian and Lebesgue phase-space
measure, not a stipulated counting coefficient. This is the classical
zero-temperature counting model, not a theorem about the spectrum of the
quantized one-body operator or the full ABJM partition function.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace AdS4CFT3.FermiGas

abbrev Phase := Fin 2 → ℝ
def potential (x : ℝ) := Real.log (2*Real.cosh (x/2))
def hamiltonian (x : Phase) : ℝ := potential (x 0) + potential (x 1)
def polygon (x : Phase) : ℝ := (|x 0|+|x 1|)/2
def width : ℝ := 2*Real.log 2

theorem potential_bounds (x : ℝ) :
    |x|/2 ≤ potential x ∧ potential x ≤ |x|/2+Real.log 2 := by
  have hx : 0 ≤ |x|/2 := by positivity
  have hc : Real.cosh (x/2) = Real.cosh (|x|/2) := by
    simpa [abs_div] using (Real.cosh_abs (x/2)).symm
  have hplus : Real.exp (|x|/2)+Real.exp (-(|x|/2)) = 2*Real.cosh (|x|/2) := by
    rw [Real.cosh_eq]; ring
  have hend := Real.exp_le_exp.mpr (show -(|x|/2) ≤ |x|/2 by linarith)
  have hnon := Real.exp_pos (-(|x|/2))
  have hpos : 0 < 2*Real.cosh (|x|/2) := by positivity
  unfold potential
  rw [hc]
  constructor
  · exact (Real.le_log_iff_exp_le hpos).mpr (by linarith)
  · apply (Real.log_le_iff_le_exp hpos).mpr
    rw [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 2)]
    linarith

theorem hamiltonian_between (x : Phase) :
    polygon x ≤ hamiltonian x ∧ hamiltonian x ≤ polygon x + width := by
  unfold polygon hamiltonian width
  constructor
  · linarith [(potential_bounds (x 0)).1, (potential_bounds (x 1)).1]
  · linarith [(potential_bounds (x 0)).2, (potential_bounds (x 1)).2]

def diamond (E : ℝ) := {x : Phase | polygon x ≤ E}
def sublevel (E : ℝ) := {x : Phase | hamiltonian x ≤ E}

theorem diamond_measure (E : ℝ) (hE : 0 ≤ E) :
    volume (diamond E) = ENNReal.ofReal (8*E^2) := by
  have hset : diamond E = {x : Phase | (∑ i, |x i| ^ (1:ℝ)) ^ (1/(1:ℝ)) ≤ 2*E} := by
    ext x
    simp only [diamond, polygon, Set.mem_ofPred_eq, Real.rpow_one, div_one,
      Fin.sum_univ_two]
    constructor <;> intro h <;> linarith
  rw [hset, MeasureTheory.volume_sum_rpow_le (Fin 2) (le_refl (1:ℝ))]
  norm_num [Real.Gamma_nat_eq_factorial]
  rw [ENNReal.ofReal_pow hE]; ring

theorem sublevel_mono : Monotone sublevel := fun _ _ hab _ hx => le_trans hx hab

theorem sublevel_finite (E : ℝ) : volume (sublevel E) ≠ ⊤ := by
  have hs : sublevel E ⊆ diamond (max E 0) := fun x h =>
    ((hamiltonian_between x).1.trans h).trans (le_max_left _ _)
  have hv := measure_mono (μ := volume) hs
  rw [diamond_measure _ (le_max_right _ _)] at hv
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv

/-- Phase-space counting with ℏ=2πk; one semiclassical state per 2πℏ. -/
def count (k : ℕ) (E : ℝ) : ℝ := volume.real (sublevel E)/(4*Real.pi^2*k)
def weylCoeff (k : ℕ) : ℝ := 2/(Real.pi^2*k)

theorem count_mono (k : ℕ) : Monotone (count k) := by
  intro a b hab
  exact div_le_div_of_nonneg_right (measureReal_mono (sublevel_mono hab) (sublevel_finite b))
    (by positivity)

theorem count_nonneg (k : ℕ) (E : ℝ) : 0 ≤ count k E := by
  unfold count
  positivity

theorem count_le {k : ℕ} (hk : 0 < k) {E : ℝ} (hE : 0 ≤ E) :
    count k E ≤ weylCoeff k*E^2 := by
  have hs : sublevel E ⊆ diamond E := fun x h => (hamiltonian_between x).1.trans h
  have hf : volume (diamond E) ≠ ⊤ := by rw [diamond_measure E hE]; exact ENNReal.ofReal_ne_top
  have hv := measureReal_mono hs hf
  rw [measureReal_def (s := diamond E), diamond_measure E hE, ENNReal.toReal_ofReal (by positivity)] at hv
  unfold count weylCoeff
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hd : 0 < 4*Real.pi^2*k := by positivity
  rw [div_le_iff₀ hd]
  convert hv using 1
  field_simp
  ring

theorem count_ge {k : ℕ} (hk : 0 < k) {E : ℝ} (hE : width ≤ E) :
    weylCoeff k*(E-width)^2 ≤ count k E := by
  have hs : diamond (E-width) ⊆ sublevel E := by
    intro x h
    change polygon x ≤ E-width at h
    change hamiltonian x ≤ E
    linarith [(hamiltonian_between x).2]
  have hv := measureReal_mono hs (sublevel_finite E)
  rw [measureReal_def (s := diamond (E-width)), diamond_measure _ (sub_nonneg.mpr hE),
    ENNReal.toReal_ofReal (by positivity)] at hv
  unfold count weylCoeff
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hd : 0 < 4*Real.pi^2*k := by positivity
  rw [le_div_iff₀ hd]
  convert hv using 1
  field_simp
  ring


/-- Zero-temperature grand potential of the phase-space counting model. -/
def grand (k : ℕ) (μ : ℝ) : ℝ := ∫ E in (0:ℝ)..μ, count k E

/-- Variational Legendre transform, not a free-energy coefficient encoded by definition. -/
def freeEnergy (k : ℕ) (N : ℝ) : ℝ :=
  sSup ((fun μ : ℝ => N*μ - grand k μ) '' Set.Ici 0)

theorem width_nonneg : 0 ≤ width := by
  unfold width
  positivity

private theorem shifted_quad_integral (a b c : ℝ) :
    (∫ E in a..b, c*(E-a)^2) = c*(b-a)^3/3 := by
  have hFTC : (∫ E in a..b, c*(E-a)^2) = c*(b-a)^3/3-c*(a-a)^3/3 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _
      (((continuous_const (y := c)).mul ((continuous_id.sub continuous_const).pow 2)).intervalIntegrable a b)
    intro E _
    have hD : HasDerivAt (fun t : ℝ => t-a) 1 E := (hasDerivAt_id E).sub_const a
    exact ((((hD.fun_pow 3).const_mul c).div_const 3).congr_deriv (by norm_num; ring))
  simpa using hFTC

theorem grand_nonneg (k : ℕ) (μ : ℝ) (hμ : 0 ≤ μ) : 0 ≤ grand k μ :=
  intervalIntegral.integral_nonneg_of_forall hμ (count_nonneg k)

theorem grand_upper (k : ℕ) (hk : 0 < k) (μ : ℝ) (hμ : 0 ≤ μ) :
    grand k μ ≤ weylCoeff k * μ^3 / 3 := by
  have h := intervalIntegral.integral_mono_on hμ
    ((count_mono k).intervalIntegrable (μ := volume))
    ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable (μ := volume) 0 μ)
    (fun E hh => count_le hk hh.1)
  have he := shifted_quad_integral 0 μ (weylCoeff k)
  simp only [sub_zero] at he
  exact h.trans_eq he

theorem grand_lower (k : ℕ) (hk : 0 < k) (μ : ℝ) (hμ : width ≤ μ) :
    weylCoeff k * (μ-width)^3 / 3 ≤ grand k μ := by
  have h := intervalIntegral.integral_mono_on hμ
    ((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).intervalIntegrable
      (μ := volume) width μ)
    ((count_mono k).intervalIntegrable (μ := volume))
    (fun E hh => count_ge hk hh.1)
  change (∫ E in width..μ, weylCoeff k*(E-width)^2) ≤ (∫ E in width..μ, count k E) at h
  rw [shifted_quad_integral] at h
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    ((count_mono k).intervalIntegrable (a := 0) (b := width) (μ := volume))
    ((count_mono k).intervalIntegrable (a := width) (b := μ) (μ := volume))
  have hnn := grand_nonneg k width width_nonneg
  unfold grand at hnn ⊢
  linarith

/-- Finite-N error bound versus the Legendre transform of the limiting diamond
Hamiltonian. Optimization is over all μ≥0, not only the presumed saddle. -/
theorem legendre_bounds (k : ℕ) (hk : 0 < k) (N : ℝ) (hN : 0 ≤ N) :
    (2*N/3)*Real.sqrt (N/weylCoeff k) ≤ freeEnergy k N ∧
    freeEnergy k N ≤ (2*N/3)*Real.sqrt (N/weylCoeff k) + width*N := by
  let C := weylCoeff k
  let s := Real.sqrt (N/C)
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hc : 0 < C := by dsimp [C,weylCoeff]; positivity
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s^2 = N/C := Real.sq_sqrt (div_nonneg hN hc.le)
  have hNs : C*s^2=N := by
    rw [hsq]; field_simp
  have hmax (t : ℝ) (ht : 0 ≤ t) :
      N*t - C*t^3/3 ≤ (2*N/3)*s := by
    have hfac : (2*N/3)*s - (N*t - C*t^3/3) =
        C/3*(t-s)^2*(t+2*s) := by rw [← hNs]; ring
    exact sub_nonneg.mp (hfac.symm ▸ (by positivity : 0 ≤ C/3*(t-s)^2*(t+2*s)))
  have hupper (μ : ℝ) (hμ : 0 ≤ μ) :
      N*μ - grand k μ ≤ (2*N/3)*s + width*N := by
    rcases le_total μ width with hl|hr
    · nlinarith only [mul_le_mul_of_nonneg_left hl hN, grand_nonneg k μ hμ,
        mul_nonneg (show 0 ≤ 2*N/3 by positivity) hs]
    · have h := hmax (μ-width) (sub_nonneg.mpr hr)
      have hg := grand_lower k hk μ hr
      change C*(μ-width)^3/3 ≤ grand k μ at hg
      linarith
  have hne : ((fun μ : ℝ => N*μ-grand k μ) '' Ici 0).Nonempty :=
    ⟨_, ⟨0, by simp, rfl⟩⟩
  have hb : BddAbove ((fun μ : ℝ => N*μ-grand k μ) '' Ici 0) := by
    refine ⟨(2*N/3)*s + width*N, ?_⟩
    rintro _ ⟨μ,hμ,rfl⟩
    exact hupper μ hμ
  constructor
  · apply le_csSup_of_le hb (show N*s-grand k s ∈ _ from ⟨s,hs,rfl⟩)
    have hlow := grand_upper k hk s hs
    change grand k s ≤ C*s^3/3 at hlow
    change (2*N/3)*s ≤ N*s-grand k s
    nlinarith only [hlow, congrArg (fun v : ℝ => v*s) hNs]
  · refine csSup_le hne ?_
    rintro _ ⟨μ,hμ,rfl⟩
    exact hupper μ hμ

/-- Fixed coefficient of the semiclassical saddle, derived twice:
`sqrt(N/C)` arises by optimizing over chemical potential; the explicit
`π sqrt(2k)/3` normalization uses the phase-cell volume 4π²k. -/
theorem coefficient_eval (k : ℕ) (hk : 0 < k) (N : ℝ) (hN : 0 ≤ N) :
    (2*N/3)*Real.sqrt (N/weylCoeff k) = (Real.pi/3)*Real.sqrt (2*(k:ℝ)*N^3) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hC : 0 < weylCoeff k := by unfold weylCoeff; positivity
  have ht : (2*N/3*Real.sqrt (N/weylCoeff k))^2 =
      ((Real.pi/3)*Real.sqrt (2*(k:ℝ)*N^3))^2 := by
    simp only [mul_pow, Real.sq_sqrt (div_nonneg hN hC.le),
      Real.sq_sqrt (by positivity : 0 ≤ 2*(k:ℝ)*N^3)]
    unfold weylCoeff
    field_simp
  have hh := congrArg Real.sqrt ht
  simpa only [Real.sqrt_sq (by positivity : 0 ≤ 2*N/3*Real.sqrt (N/weylCoeff k)),
    Real.sqrt_sq (by positivity : 0 ≤ Real.pi/3*Real.sqrt (2*(k:ℝ)*N^3))] using hh

/-- This uniform, explicit O(N) error is subleading to the N^(3/2) answer.
There is no claim that the phase-space count is the exact quantum count. -/
theorem fermi_free_energy_bounds (k : ℕ) (hk : 0 < k) (N : ℝ) (hN : 0 ≤ N) :
    (Real.pi/3)*Real.sqrt (2*(k:ℝ)*N^3) ≤ freeEnergy k N ∧
    freeEnergy k N ≤ (Real.pi/3)*Real.sqrt (2*(k:ℝ)*N^3) + 2*Real.log 2*N := by
  rw [← coefficient_eval k hk N hN]
  exact legendre_bounds k hk N hN

/-- The phase-space variational free energy differs from the gravity on-shell
action coefficient by at most 2 N log 2 under the classical flux input. -/
theorem gravity_fermi_comparison {k N : ℕ} {R ell : ℝ} (hk : 0 < k) (hR : 0 < R)
    (hEll : 0 < ell) (hflux : (6/R)*(R^7*Gravity.unitLensVolume k) = (2*Real.pi*ell)^6*N) :
    let Fg := Real.pi*(R/2)^2/(2*Gravity.reducedNewton ell R k)
    Fg ≤ freeEnergy k N ∧ freeEnergy k N ≤ Fg + 2*Real.log 2*N := by
  dsimp only
  rw [Gravity.m2_classical_coefficient hk hR hEll hflux]
  exact fermi_free_energy_bounds k hk _ (by positivity)

#print axioms hamiltonian_between
#print axioms diamond_measure
#print axioms fermi_free_energy_bounds
#print axioms gravity_fermi_comparison


private theorem coeff_factor (k : ℕ) (N : ℝ) (hN : 0 ≤ N) :
    Real.pi/3 * Real.sqrt (2*(k:ℝ)*N^3) =
       (Real.pi/3*Real.sqrt (2*(k:ℝ)))*(N*Real.sqrt N) := by
  rw [Real.sqrt_mul (by positivity), show N^3=N^2*N by ring,
      Real.sqrt_mul (sq_nonneg N), Real.sqrt_sq hN]
  ring

/-- In the fixed-k limit the error vanishes after division by N sqrt(N).
The coefficient is computed for the classical phase-space theory. -/
theorem freeEnergy_large_N (k : ℕ) (hk : 0 < k) :
    Tendsto (fun N : ℝ => freeEnergy k N / (N*Real.sqrt N)) atTop
      (𝓝 ((Real.pi/3)*Real.sqrt (2*(k:ℝ)))) := by
  let A : ℝ := (Real.pi/3)*Real.sqrt (2*(k:ℝ))
  have hw : Tendsto (fun N : ℝ => width/Real.sqrt N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have hh : Tendsto (fun N : ℝ => A + width/Real.sqrt N) atTop (𝓝 A) := by
    simpa using hw.const_add A
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with N hN
    have h := (fermi_free_energy_bounds k hk N hN.le).1
    rw [coeff_factor k N hN.le] at h
    exact (le_div_iff₀ (mul_pos hN (Real.sqrt_pos.mpr hN))).mpr h
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with N hN
    have h := (fermi_free_energy_bounds k hk N hN.le).2
    rw [coeff_factor k N hN.le] at h
    change freeEnergy k N/(N*Real.sqrt N) ≤ A + width/Real.sqrt N
    rw [div_le_iff₀ (mul_pos hN (Real.sqrt_pos.mpr hN))]
    calc
      freeEnergy k N ≤ A*(N*Real.sqrt N) + width*N := h
      _ = _ := by field_simp [(Real.sqrt_pos.mpr hN).ne']

/-- Integrated cross-check: the 11D block Einstein equations determine the flux
and AdS/sphere radius ratio. The classical charge quantization and zero-mode
Newton reduction then give the same leading coefficient as the independent
boundary phase-space saddle. No quantum Weyl law or finite-N duality is assumed. -/
theorem einsteinFlux_fermi_bridge {k N : ℕ} {L R z f ell : ℝ}
    (hk : 0 < k) (hL : 0 < L) (hR : 0 < R) (hz : z ≠ 0) (hf : 0 ≤ f)
    (hEll : 0 < ell) (hEin : FreundRubin.EinsteinBlocks L R z f)
    (hcharge : f*(R^7*Gravity.unitLensVolume k) = (2*Real.pi*ell)^6*N) :
    let A := (Real.pi/3)*Real.sqrt (2*(k:ℝ)*(N:ℝ)^3)
    Tendsto (Gravity.ballRegulatedAction L (Gravity.reducedNewton ell R k)) atTop (𝓝 A) ∧
    A ≤ freeEnergy k N ∧ freeEnergy k N ≤ A + width*N := by
  have hrad := FreundRubin.sphere_radius_eq_twice_ads L R z f hL hR hz hEin
  have hfld := FreundRubin.electric_flux_eq_three_over_ads L R z f hL hz hf hEin
  have hrad' : R/2=L := by linarith
  have hfld' : f=6/R := by rw [hfld, hrad]; field_simp; norm_num
  rw [hfld'] at hcharge
  exact ⟨hrad' ▸ Gravity.ball_action_m2 hk hR hEll hcharge,
    fermi_free_energy_bounds k hk _ (by positivity)⟩

#print axioms freeEnergy_large_N
#print axioms einsteinFlux_fermi_bridge

end AdS4CFT3.FermiGas
