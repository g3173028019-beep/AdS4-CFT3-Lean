import AdS4CFT3.HydroDensityThermalLines
import AdS4CFT3.HydroDensityHeatCapacities

/-!
# Three-peak intensity budget and the charge-dependent Landau–Placzek ratio

The integrals below are integrals of the limiting line profiles (each in
its own ω/q² detuning coordinate), not a finite-q global sum rule. The
total is compared with the charge susceptibility differentiated on the
RN isotherm; the individual terms had been obtained from distinct
source-to-response singular perturbations.
-/
noncomputable section
open Real Complex Set MeasureTheory Filter
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.Spectral
namespace RN

/-- Charged planar RN horizon coefficients in r_h=1 units. The adapter
identifies these with the existing radial project symbols on 0<a<3. -/
def soundWeight (a : ℝ) := 4*a/(3*(1+a))
def horizonOverlap (a : ℝ) := (3-a)/(3*(1+a))
def diffWidth (a : ℝ) := (3+a)/(3*(1+a))
def soundWidth (a : ℝ) := 1/(6*(1+a))
def isoSuscept (a : ℝ) := 3*(1+a)/(3+a)

theorem diff_width_pos {a : ℝ} (h : 0<a) : 0<diffWidth a := by unfold diffWidth; positivity
theorem sound_width_pos {a : ℝ} (h : 0<a) : 0<soundWidth a := by unfold soundWidth; positivity

def centralArea (a β : ℝ) : ℝ := ∫ u : ℝ, rayleigh β (horizonOverlap a) (diffWidth a) u
def sideArea (a β : ℝ) : ℝ := ∫ u : ℝ, brillouin β (soundWeight a) (soundWidth a) u

theorem central_area {a : ℝ} (h : 0<a) (β : ℝ) :
    centralArea a β = π*((2/β)*(horizonOverlap a)^2/diffWidth a) :=
  line_mass _ (diff_width_pos h)

theorem side_area {a : ℝ} (h : 0<a) (β : ℝ) :
    sideArea a β = π*((2/β)*soundWeight a) :=
  line_mass _ (sound_width_pos h)

/-- Fluctuating central area plus the two propagating side areas gives
the isothermal susceptibility. This is an identity of limiting profile
integrals, not a claim that finite-q nonhydrodynamic tails vanish. -/
theorem total_area_normalised {a β : ℝ} (h : 0<a) (hb : 0<β) :
    (centralArea a β + 2*sideArea a β)/(2*π) = isoSuscept a/β := by
  rw [central_area h,side_area h]
  unfold isoSuscept horizonOverlap diffWidth soundWeight
  field_simp [hb.ne', pi_ne_zero,show 1+a≠0 by positivity,show 3+a≠0 by positivity] <;> ring

/-- Central integrated weight divided by the sum of the two identical
sideband weights. The project dimensionless parameter is `a=Q²`, so
the low-charge divergence is 1/Q², not 1/Q. -/
def LP (a : ℝ) : ℝ := (3-a)^2/(8*a*(3+a))

theorem profile_ratio {a β : ℝ} (h : 0<a) (hb : 0<β) :
    centralArea a β / (2*sideArea a β) = LP a := by
  rw [central_area h,side_area h]
  unfold LP horizonOverlap diffWidth soundWeight
  have n1 : 1+a ≠ 0 := by positivity
  have n3 : 3+a ≠ 0 := by positivity
  field_simp [hb.ne', h.ne', Real.pi_ne_zero,n1,n3] <;> ring

theorem side_and_central_positive {a β : ℝ} (h : 0<a) (hot : a<3) (hb : 0<β) :
    0 < centralArea a β ∧ 0 < sideArea a β := by
  rw [central_area h,side_area h]
  have hp : 0<horizonOverlap a := by unfold horizonOverlap; have := sub_pos.mpr hot; positivity
  have dp := diff_width_pos h
  have bp : 0<soundWeight a := by unfold soundWeight; positivity
  constructor <;> positivity

theorem lp_strictAnti : StrictAntiOn LP (Ioo 0 3) := by
  intro a ha b hb ab
  have na : 0 < (3-a)^2 := sq_pos_of_pos (sub_pos.mpr ha.2)
  have nb : 0 < (3-b)^2 := sq_pos_of_pos (sub_pos.mpr hb.2)
  have nab : (3-b)^2 < (3-a)^2 := by
    nlinarith [mul_pos (sub_pos.mpr ab) (show 0 < (3-b)+(3-a) by linarith [ha.2,hb.2])]
  have da : 0 < 8*a*(3+a) := by have := ha.1; positivity
  have db : 0 < 8*b*(3+b) := by have := hb.1; positivity
  have dab : 8*a*(3+a) < 8*b*(3+b) := by
    nlinarith [mul_pos (sub_pos.mpr ab) (show 0<3+a+b by linarith [ha.1,hb.1])]
  unfold LP
  exact (div_lt_div_of_pos_right nab db).trans
    (div_lt_div_of_pos_left na da dab)

def crossover : ℝ := (-15+12*sqrt 2)/7

private theorem root_bounds : 5/4 < sqrt 2 ∧ sqrt 2 < 3/2 := by
  have hs := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have h0 := Real.sqrt_nonneg 2
  constructor
  · by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤5/4+sqrt 2 by linarith)]
  · by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤sqrt 2+3/2 by linarith)]

theorem crossover_physical : crossover ∈ Ioo 0 3 := by
  obtain ⟨h,l⟩ := root_bounds
  unfold crossover
  constructor <;> linarith

theorem equal_peak_weight : LP crossover = 1 := by
  have hp := crossover_physical.1
  have hn : 8*crossover*(3+crossover) ≠ 0 := by positivity
  apply (div_eq_iff hn).mpr
  unfold crossover
  have hs := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  nlinarith

/-- Exactly one physical charge balances the central peak against *both*
sound peaks. Either inequality fixes which process carries more weight. -/
theorem crossover_classification {a : ℝ} (h : a∈Ioo 0 3) :
    (LP a = 1 ↔ a=crossover) ∧
    (1 < LP a ↔ a<crossover) ∧
    (LP a < 1 ↔ crossover<a) := by
  have c := crossover_physical
  rw [← equal_peak_weight]
  constructor
  · constructor
    · intro e
      rcases lt_trichotomy a crossover with I|I|I
      · exact False.elim ((lp_strictAnti h c I).ne' e)
      · exact I
      · exact False.elim ((lp_strictAnti c h I).ne e)
    · rintro rfl; rfl
  constructor
  · constructor
    · intro k
      by_contra! n
      exact (not_lt_of_ge (lp_strictAnti.antitoneOn c h n)) k
    · exact lp_strictAnti h c
  · constructor
    · intro k
      by_contra! n
      exact (not_lt_of_ge (lp_strictAnti.antitoneOn h c n)) k
    · exact lp_strictAnti c h

/-- Coefficient of the neutral divergence; the formalism has not been
applied at exactly vanishing mixing. -/
theorem neutral_scaled_ratio :
    Tendsto (fun a : ℝ => a*LP a) (𝓝[>]0) (𝓝 (3/8)) := by
  have c : ContinuousAt (fun a : ℝ => (3-a)^2/(8*(3+a))) 0 := by
    fun_prop (disch := norm_num)
  have t := c.continuousWithinAt.tendsto (s := Ioi 0)
  norm_num only [sub_zero,add_zero] at t
  norm_num at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with a am
  have an : a≠0 := (show 0<a from am).ne'
  unfold LP
  field_simp [an] <;> ring

/-- Quadratic suppression of the central line as the extremal endpoint
is approached *after* the thermal scaling limit. This says nothing about
a simultaneous T→0, q→0 limit. -/
theorem extremal_scaled_ratio :
    Tendsto (fun a : ℝ => LP a/(3-a)^2) (𝓝[<]3) (𝓝 (1/144)) := by
  have c : ContinuousAt (fun a : ℝ => 1/(8*a*(3+a))) 3 := by
    fun_prop (disch := norm_num)
  have t := c.continuousWithinAt.tendsto (s := Iio 3)
  convert t.congr' _ using 1
  · norm_num
  · filter_upwards [self_mem_nhdsWithin (s := Iio (3:ℝ))] with a am
    have an : 3-a ≠ 0 := (sub_pos.mpr (show a<3 from am)).ne'
    unfold LP
    field_simp [an] <;> ring

/-- Landau–Placzek equality tested against heat capacities along two true RN
equation-of-state curves. Neither heat capacity was defined by a spectral
weight. In particular the ratio compares the central line to *both* sides. -/
theorem landau_placzek_heat_capacity {Q r β : ℝ} (qp : 0<Q) (rp : 0<r)
    (hot : Q^2<3) (hb : 0<β) :
    centralArea (Q^2) β/(2*sideArea (Q^2) β) = cp Q r/cn Q r - 1 := by
  rw [profile_ratio (sq_pos_of_pos qp) hb,(capacity_ratio qp rp hot).2.2]
  unfold LP
  field_simp [qp.ne',show 3+Q^2≠0 by positivity] <;> ring

end RN
end AdS4CFT3.Planar.Hydro.Spectral
