import AdS4CFT3.VaidyaMembraneWorldline

/-!
# Exact strip quench value for the derived large-region membrane functional

At the final time the two lines are fixed at ±R. Free pieces can end
on the initial preparation plane (zero initial extensive entropy);
alternatively the pieces join at a common tip in the time slab.
Each piece may follow an arbitrary regular time graph and the two
pieces are ordered. The infimum is an actual minimum:
2 min(T v_E,R). The crossover is not the earliest time that a joining
cone fits: R/v_B < R/v_E. This proves the membrane problem with the
stated initial condition, not a finite-size nonlinear HRT selection.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.VaidyaMembrane

structure InitialPair (T R : ℝ) where
  left : Worldline 0 T
  right : Worldline 0 T
  left_anchor : left.position T= -R
  right_anchor : right.position T=R
  ordered : ∀t∈Icc (0:ℝ) T,left.position t≤right.position t

structure ReturningPair (T R : ℝ) where
  start : ℝ
  inSlab : start∈Icc (0:ℝ) T
  left : Worldline start T
  right : Worldline start T
  contact : left.position start=right.position start
  left_anchor : left.position T= -R
  right_anchor : right.position T=R
  ordered : ∀t∈Icc start T,left.position t≤right.position t

def endpointSpectrum (T R : ℝ) :=
  {c:ℝ | (∃I : InitialPair T R,c=I.left.cost+I.right.cost) ∨
    (∃J : ReturningPair T R,c=J.left.cost+J.right.cost)}
def stripValue (T R : ℝ) := 2*min (T*entanglementSpeed) R

theorem free_plane_lower {T R : ℝ} (P : InitialPair T R) :
    2*T*entanglementSpeed≤P.left.cost+P.right.cost := by
  have A := P.left.time_calibration; have B := P.right.time_calibration
  rw [sub_zero] at A B; linarith only [A,B]

theorem tip_pair_lower {T R : ℝ} (P : ReturningPair T R) : 2*R≤P.left.cost+P.right.cost := by
  have A := (abs_le.mp P.left.spatial_calibration).1
  have B := (abs_le.mp P.right.spatial_calibration).2
  rw [P.left_anchor,P.contact] at A; rw [P.right_anchor] at B; linarith only [A,B]

def verticalPair {T R : ℝ} (H : 0≤T) (P : 0≤R) : InitialPair T R where
  left := Worldline.straight H (-R) 0 (by norm_num)
  right := Worldline.straight H R 0 (by norm_num)
  left_anchor := by simp [Worldline.straight]
  right_anchor := by simp [Worldline.straight]
  ordered := fun t _=>by simp [Worldline.straight]; linarith

theorem vertical_value {T R : ℝ} (H : 0≤T) (P : 0≤R) :
    2*T*entanglementSpeed∈endpointSpectrum T R := by
  refine Or.inl ⟨verticalPair H P,?_⟩
  simp only [verticalPair,Worldline.straight_cost,sub_zero,entanglementSpeed]; ring

def coneStart (T R : ℝ) := T-R/horizonSpeed

theorem cone_in_slab {T R : ℝ} (P : 0≤R) (Fits : R≤T*horizonSpeed) : coneStart T R∈Icc (0:ℝ) T := by
  have h := neutral_shock_speed.2.2; unfold coneStart
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ h).mpr Fits),sub_le_self _ (div_nonneg P h.le)⟩

def butterflyPair {T R : ℝ} (P : 0≤R) (Fits : R≤T*horizonSpeed) : ReturningPair T R where
  start := coneStart T R
  inSlab := cone_in_slab P Fits
  left := Worldline.straight (cone_in_slab P Fits).2 0 (-horizonSpeed) (by rw [neg_sq,neutral_shock_speed.2.1]; norm_num)
  right := Worldline.straight (cone_in_slab P Fits).2 0 horizonSpeed (by rw [neutral_shock_speed.2.1]; norm_num)
  contact := by simp [Worldline.straight]
  left_anchor := by simp [Worldline.straight,coneStart,neutral_shock_speed.2.2.ne']
  right_anchor := by simp [Worldline.straight,coneStart,neutral_shock_speed.2.2.ne']
  ordered := fun t S=>by
    have p := mul_nonneg (sub_nonneg.mpr S.1) neutral_shock_speed.2.2.le
    simp only [Worldline.straight,zero_add,mul_neg]; linarith only [p]

theorem butterfly_value {T R : ℝ} (P : 0≤R) (Fits : R≤T*horizonSpeed) :
    2*R∈endpointSpectrum T R := by
  refine Or.inr ⟨butterflyPair P Fits,?_⟩
  change 2*R=(∫_ in coneStart T R..T,membraneTension (-horizonSpeed))+(∫_ in coneStart T R..T,membraneTension horizonSpeed)
  simp only [intervalIntegral.integral_const,smul_eq_mul,reflected_tension,horizon_tangency_value.2,coneStart]
  field_simp [neutral_shock_speed.2.2.ne']; ring

theorem strip_global_minimum {T R : ℝ} (H : 0≤T) (P : 0≤R) :
    IsLeast (endpointSpectrum T R) (stripValue T R) := by
  constructor
  · by_cases E : T*entanglementSpeed≤R
    · rw [stripValue,min_eq_left E]; simpa only [mul_assoc] using vertical_value H P
    · rw [stripValue,min_eq_right (le_of_not_ge E)]
      apply butterfly_value P
      exact (le_of_not_ge E).trans (mul_le_mul_of_nonneg_left signal_speeds_separated.2.1.le H)
  · rintro c (⟨I,rfl⟩|⟨J,rfl⟩)
    · have A := mul_le_mul_of_nonneg_left (min_le_left (T*entanglementSpeed) R) (by norm_num : (0:ℝ)≤2)
      unfold stripValue; linarith only [A,free_plane_lower I]
    · have A := mul_le_mul_of_nonneg_left (min_le_right (T*entanglementSpeed) R) (by norm_num : (0:ℝ)≤2)
      exact A.trans (tip_pair_lower J)

theorem strip_saturation_times {R : ℝ} (P : 0<R) :
    R/horizonSpeed<R/entanglementSpeed ∧ stripValue (R/entanglementSpeed) R=2*R := by
  obtain ⟨e,g,_⟩ := signal_speeds_separated
  refine ⟨div_lt_div_of_pos_left P e g,?_⟩
  simp [stripValue,e.ne']

#print axioms strip_global_minimum
#print axioms strip_saturation_times
end AdS4CFT3.VaidyaMembrane
