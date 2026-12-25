import AdS4CFT3.MellinOddKKSixthChargeUnits
/-!
# Actual Einstein phase versus positivity of normalized primary weights

At physical charge the fifth and sixth shell entries, including the
scalar, have strictly positive reduced weights. A real source in the
original units need not be positive: its common odd-KK Einstein phase
can be negative. Consequently each available signed row has the sign
of its own measured scalar normalization, and no member can vanish.
This concerns the mixed weighted sum, not individual operators in a
degenerate multiplet.
-/
namespace AdS4CFT3.MellinOddKKHighShellPhysicalSign
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKSixthTriangle (table)
open MellinOddKKSixthChargeUnits (Raw primary)
set_option maxHeartbeats 2400000

theorem reduced {p:ℚ} (regular:1<p) {q l:ℕ} (high:q+l=5 ∨ q+l=6):
    0<table p q l:=by
  have pp:0<p:=zero_lt_one.trans regular
  have p1:0<p-1:=sub_pos.mpr regular
  have Q:q≤6:=by omega
  have L:l≤6:=by omega
  interval_cases q <;> interval_cases l
  all_goals try omega
  all_goals simp only [table,MellinOddKKFifthTriangle.table,
    MellinOddKKSixthTriangle.spin12,MellinOddKKSixthTriangle.spin10,MellinOddKKSixthTriangle.spin8,
    MellinOddKKSixthTriangle.spin6,MellinOddKKSixthTriangle.spin4,MellinOddKKSixthTriangle.spin2,
    MellinOddKKSixthTriangle.scalar,MellinOddKKFifthTriangle.spin10,MellinOddKKFifthTriangle.spin8,
    MellinOddKKFifthTriangle.spin6,MellinOddKKFifthTriangle.spin4,MellinOddKKFifthTriangle.spin2,
    MellinOddKKFifthTriangle.scalar] <;> positivity

theorem sign {p:ℚ} (regular:1<p) {A:ℝ} (nz:A≠0) {Y:ℕ→ℕ→ℝ}
    (ward:Raw p A Y) {q l:ℕ} (high:q+l=5 ∨ q+l=6)
    (measured:spectrum p q l=table p q l):
    (0<Y q l ↔ 0<A) ∧ (Y q l<0 ↔ A<0) ∧ Y q l≠0:=by
  have norm:=primary regular nz ward (q:=q) (l:=l) (by omega)
  rw [measured] at norm
  have e: Y q l=(table p q l:ℝ)*A:=(div_eq_iff nz).mp norm
  have pos:0<(table p q l:ℝ):=by exact_mod_cast reduced regular high
  rw [e]
  refine ⟨mul_pos_iff_of_pos_left pos,?_,mul_ne_zero pos.ne' nz⟩
  simpa only [mul_zero] using (mul_lt_mul_iff_right₀ (b:=A) (c:=0) pos)
#print axioms sign
end AdS4CFT3.MellinOddKKHighShellPhysicalSign
