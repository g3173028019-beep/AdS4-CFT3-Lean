import AdS4CFT3.AnnularRTCoexistence

/-!
# The optimized area has a genuine first-order kink

The actual normalized vacuum half area is the minimum of the two-cap
constant and the charged support lines; a matching realized extremum
attains it below the transition. The function is nondecreasing and
concave. At coexistence both a constant line and a line of strictly
positive scale charge touch it from above, proving nondifferentiability
without postulating a smooth choice of optimal waist.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

def selectedWaist (w : ℝ) (h : 0<w ∧ w<criticalModulus) := Classical.choose (actual_minimizing_catenoid h.1 h.2)
def optimizedHalf (w : ℝ) := if h : 0<w ∧ w<criticalModulus then finiteHalfArea (selectedWaist w h) else -1

theorem select_spec {w : ℝ} (h : 0<w ∧ w<criticalModulus) :
    MinimizingWaist w (selectedWaist w h) ∧ connectedArea (selectedWaist w h)< -2 :=
  Classical.choose_spec (actual_minimizing_catenoid h.1 h.2)

theorem optimized_above {w : ℝ} (h : criticalModulus≤w) : optimizedHalf w= -1 := by
  simp [optimizedHalf,show ¬(0<w ∧ w<criticalModulus) from fun k=>h.not_gt k.2]

theorem optimized_below {w : ℝ} (h : 0<w ∧ w<criticalModulus) :
    optimizedHalf w=finiteHalfArea (selectedWaist w h) := dif_pos h

theorem optimized_le_caps (w : ℝ) : optimizedHalf w≤ -1 := by
  by_cases h : 0<w ∧ w<criticalModulus
  · rw [optimized_below h]; have H := (select_spec h).2; unfold connectedArea at H; linarith
  · simp [optimizedHalf,h]

theorem optimized_le_support {w a : ℝ} (wp : 0<w) (A : a∈Ioo (0:ℝ) 1) : optimizedHalf w≤supportingAction w a := by
  by_cases h : w<criticalModulus
  · rw [optimized_below ⟨wp,h⟩]; exact (select_spec ⟨wp,h⟩).1.2.2 a A
  · rw [optimized_above (le_of_not_gt h)]; exact no_negative_support_at_or_above (le_of_not_gt h) a A

theorem support_changes_with_width {u w a : ℝ} :
    supportingAction w a-supportingAction u a=waistCharge a*(w-u) := by unfold supportingAction; ring

theorem optimizer_monotone : MonotoneOn optimizedHalf (Ioi (0:ℝ)) := by
  intro u U w W h
  by_cases top : criticalModulus≤w
  · rw [optimized_above top]; exact optimized_le_caps u
  · let a := selectedWaist w ⟨W,lt_of_not_ge top⟩
    have M := (select_spec (show 0<w ∧ w<criticalModulus from ⟨W,lt_of_not_ge top⟩)).1
    have A : a∈Ioo (0:ℝ) 1 := M.1
    have q : 0≤waistCharge a := div_nonneg (sqrt_nonneg _) (sq_nonneg _)
    rw [optimized_below ⟨W,lt_of_not_ge top⟩,←support_on_matching_waist M.2.1]
    apply (optimized_le_support U A).trans
    exact sub_nonneg.mp ((support_changes_with_width (w:=w) (u:=u) (a:=a)).symm ▸ mul_nonneg q (sub_nonneg.mpr h))

theorem optimizer_concave : ConcaveOn ℝ (Ioi (0:ℝ)) optimizedHalf := by
  refine ⟨convex_Ioi _,?_⟩
  intro x X y Y k l K L sum
  have P : 0<k*x+l*y := by
    rcases eq_or_lt_of_le K with z|p
    · have e : l=1 := by linarith
      rw [←z,e,zero_mul,zero_add,one_mul]; exact Y
    · exact add_pos_of_pos_of_nonneg (mul_pos p X) (mul_nonneg L Y.le)
  change k*optimizedHalf x+l*optimizedHalf y≤optimizedHalf (k*x+l*y)
  by_cases H : criticalModulus≤k*x+l*y
  · rw [optimized_above H]
    linarith only [mul_le_mul_of_nonneg_left (optimized_le_caps x) K,mul_le_mul_of_nonneg_left (optimized_le_caps y) L,sum]
  · let z := k*x+l*y
    let a := selectedWaist z ⟨P,lt_of_not_ge H⟩
    have M := (select_spec (show 0<z ∧ z<criticalModulus from ⟨P,lt_of_not_ge H⟩)).1
    have A : a∈Ioo (0:ℝ) 1 := M.1
    have C : supportingAction z a=k*supportingAction x a+l*supportingAction y a := by
      unfold supportingAction z; linear_combination (norm:=ring_nf) -(finiteHalfArea a-waistCharge a*halfWidth a)*sum
    change _≤optimizedHalf z
    rw [optimized_below ⟨P,lt_of_not_ge H⟩,←support_on_matching_waist M.2.1,C]
    exact add_le_add (mul_le_mul_of_nonneg_left (optimized_le_support X A) K) (mul_le_mul_of_nonneg_left (optimized_le_support Y A) L)

theorem strict_support_past_transition {w : ℝ} (high : criticalModulus<w) {a : ℝ} (A : a∈Ioo (0:ℝ) 1) :
    -1<supportingAction w a := by
  have q : 0<waistCharge a := div_pos (sqrt_pos.mpr (ang_pos A)) (sq_pos_of_pos A.1)
  have H := no_negative_support_at_or_above le_rfl a A
  have r := support_changes_with_width (w:=w) (u:=criticalModulus) (a:=a)
  linarith only [H,r,mul_pos q (sub_pos.mpr high)]

theorem optimized_action_has_kink : ¬DifferentiableAt ℝ optimizedHalf criticalModulus := by
  intro H
  obtain ⟨a,M,area⟩ := critical_saddle_coexists
  have cp : 0<criticalModulus := (show (0:ℝ)<π/18 by positivity).trans winning_interval.1
  have atCap := optimized_above (w:=criticalModulus) le_rfl
  have maxAt : IsLocalMax optimizedHalf criticalModulus := by
    filter_upwards with x; rw [atCap]; exact optimized_le_caps x
  have D : HasDerivAt optimizedHalf 0 criticalModulus := maxAt.deriv_eq_zero ▸ H.hasDerivAt
  have F : HasDerivAt (fun w=>supportingAction w a) (waistCharge a) criticalModulus := by
    apply ((((hasDerivAt_id' criticalModulus).sub_const (halfWidth a)).const_mul (waistCharge a)).const_add (finiteHalfArea a)).congr_deriv
    ring
  have minAt : IsLocalMin (fun w=>supportingAction w a-optimizedHalf w) criticalModulus := by
    filter_upwards [Ioi_mem_nhds cp] with u U
    have z : finiteHalfArea a= -1 := by unfold connectedArea at area; linarith
    simp only [support_on_matching_waist M.2.1,z,atCap,sub_self]
    exact sub_nonneg.mpr (optimized_le_support U M.1)
  have e := minAt.deriv_eq_zero
  rw [(F.fun_sub D).deriv,sub_zero] at e
  exact (div_pos (sqrt_pos.mpr (ang_pos M.1)) (sq_pos_of_pos M.1.1)).ne' e

#print axioms optimizer_concave
#print axioms optimized_action_has_kink
end AdS4CFT3.AnnularRT
