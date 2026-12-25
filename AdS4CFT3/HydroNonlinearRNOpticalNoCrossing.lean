import AdS4CFT3.HydroNonlinearRNOpticalRigidity

/-!
# Exact characterization of an isothermal pair with no polarized crossing

Three fixed polarizations, computed from the finite-bias moments,
suffice for this test. If none crosses, the full diagonal absorption
difference in every source is its signed total area multiplied by one
nonnegative, even, continuous, integrable function of unit mass.
Conversely such a factorization excludes *all* sign-changing crossings.
The test concerns the finite real-frequency response of the bulk.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 530000
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
open Mixed Grand

def LockedShape (β α b K : ℝ) : Prop :=
  (∀ω,0≤commonShape β α b K ω) ∧
  ∀(u:Source) (ω:ℝ),difference β α b K u u ω=commonShape β α b K ω*measuredArea β α b K u u

theorem gain_area_pos {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (lt : α<b) (kn : K≠0) :
    let u:=mixedDetector (nullSlope β α b+1)
    0<measuredArea β α b K u u := by
  have m:0<momentScale β K := mul_pos (mul_pos Real.pi_pos (one_div_pos.mpr bp)) (sq_pos_of_ne_zero kn)
  have n:=density_shift_positive bp lt
  dsimp only; rw [tuned_detector_sum bp ap lt kn 1]; positivity

theorem locked_or_three_crossings {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (lt : α<b) (kn : K≠0) :
    let n:=mixedDetector (nullSlope β α b); let g:=mixedDetector (nullSlope β α b+1)
    Bipolar (difference β α b K electricSource electricSource) ∨ Bipolar (difference β α b K n n) ∨
    Bipolar (difference β α b K g g) ∨ LockedShape β α b K := by
  let g:=mixedDetector (nullSlope β α b+1)
  rcases crossing_or_common_shape bp ap lt kn with a|b0|factor
  · exact Or.inl a
  · exact Or.inr (Or.inl b0)
  refine Or.inr (Or.inr ?_)
  by_cases h:∀ω,0≤commonShape β α b K ω
  · exact Or.inr ⟨h,factor⟩
  · push_neg at h; obtain ⟨k,h⟩:=h
    have pos:∃ω,0<commonShape β α b K ω := by
      by_contra! neg; have e:(∫ω:ℝ,commonShape β α b K ω)≤0 := integral_nonpos neg
      rw [(shape_calibration bp ap lt kn).2.2] at e; linarith
    obtain ⟨j,J⟩:=pos
    have m:0<measuredArea β α b K g g := gain_area_pos bp ap lt kn
    apply Or.inl; apply positive_axis_bipolar (continuous_difference bp ap (ap.trans lt) kn g g)
      (difference_even β α b K g g) (by simp [difference])
    · exact ⟨j,(factor g j) ▸ mul_pos J m⟩
    · exact ⟨k,(factor g k) ▸ mul_neg_of_neg_of_pos h m⟩

theorem locked_has_no_crossings {β α b K : ℝ} (s : LockedShape β α b K) (u : Source) :
    ¬Bipolar (difference β α b K u u) := by
  rintro ⟨x,y,_,_,_,_,_,p,n,_⟩
  rw [s.2 u x] at p; rw [s.2 u y] at n
  by_cases h:0≤measuredArea β α b K u u
  · exact (not_lt.mpr (mul_nonneg (s.1 y) h)) n
  · exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (s.1 x) (le_of_not_ge h))) p

theorem crossing_rigidity_iff {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (lt : α<b) (kn : K≠0) :
    (∀u:Source,¬Bipolar (difference β α b K u u)) ↔ LockedShape β α b K := by
  refine ⟨?_,locked_has_no_crossings⟩
  intro none
  rcases locked_or_three_crossings bp ap lt kn with j|n|g|locked
  · exact (none _ j).elim
  · exact (none _ n).elim
  · exact (none _ g).elim
  · exact locked

/-- Conversely, a single discrepancy from the total-area spectral
shape certifies a crossing for one of three preassigned detectors. -/
theorem mismatch_forces_crossing {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (lt : α<b) (kn : K≠0)
    (u : Source) (ω : ℝ) (bad : difference β α b K u u ω≠commonShape β α b K ω*measuredArea β α b K u u) :
    let n:=mixedDetector (nullSlope β α b); let g:=mixedDetector (nullSlope β α b+1)
    Bipolar (difference β α b K electricSource electricSource) ∨ Bipolar (difference β α b K n n) ∨
      Bipolar (difference β α b K g g) := by
  rcases locked_or_three_crossings bp ap lt kn with j|n|g|locked
  · exact Or.inl j
  · exact Or.inr (Or.inl n)
  · exact Or.inr (Or.inr g)
  · exact (bad (locked.2 u ω)).elim

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
