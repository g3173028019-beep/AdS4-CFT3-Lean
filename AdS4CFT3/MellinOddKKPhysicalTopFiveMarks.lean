import AdS4CFT3.MellinOddKKNewtonTopFiveRatioFour
import AdS4CFT3.MellinOddKKPhysicalTopThreeMarks
/-!
# Exact upper five markers of the actual angular shell

Extend the physical multiplicity cancellation from the top
three to the top five Newton coefficients. The new closed
ratios retain all original external-spin denominators and
true descending binomial occupancy. These are exactly the
additional outer coefficients required for the all-depth
lowest-plus-four even wave.
-/
namespace AdS4CFT3.MellinOddKKPhysicalTopFiveMarks
open MellinOddKKBandLimitedDescendant (coeff)
open MellinOddKKNewtonDeficitRecurrence (deficit)
open MellinOddKKNewtonTopFiveRatios (R3 R4)
open MellinOddKKPhysicalTopThreeMarks (adjacent preceding)
open MellinOddKKDescendantColumnMarker (delta)
open MellinOddKKDescendantColumnProfile (profile)
noncomputable section

theorem previous3 (M D:ℕ) (H:2*D≤M) (D0:2≤D):
    ((M:ℚ)-2*(D:ℚ)+3)*(M.choose (2*D-3):ℚ)=
      (2*(D:ℚ)-2)*(M.choose (2*D-2):ℚ):=by
  have E:=Nat.choose_succ_right_eq M (2*D-3)
  rw [show 2*D-3+1=2*D-2 by omega,show M-(2*D-3)=M-2*D+3 by omega] at E
  have F:((M.choose (2*D-2):ℚ)*((2*D-2:ℕ):ℚ))=
      (M.choose (2*D-3):ℚ)*((M-2*D+3:ℕ):ℚ):=by exact_mod_cast E
  rw [Nat.cast_sub (by omega:2≤2*D),Nat.cast_add,Nat.cast_sub H] at F
  push_cast at F
  linear_combination -F

theorem previous4 (M D:ℕ) (H:2*D≤M) (D0:2≤D):
    ((M:ℚ)-2*(D:ℚ)+4)*(M.choose (2*D-4):ℚ)=
      (2*(D:ℚ)-3)*(M.choose (2*D-3):ℚ):=by
  have E:=Nat.choose_succ_right_eq M (2*D-4)
  rw [show 2*D-4+1=2*D-3 by omega,show M-(2*D-4)=M-2*D+4 by omega] at E
  have F:((M.choose (2*D-3):ℚ)*((2*D-3:ℕ):ℚ))=
      (M.choose (2*D-4):ℚ)*((M-2*D+4:ℕ):ℚ):=by exact_mod_cast E
  rw [Nat.cast_sub (by omega:3≤2*D),Nat.cast_add,Nat.cast_sub H] at F
  push_cast at F
  linear_combination -F

theorem choose_three (M D:ℕ) (H:2*D≤M) (D0:2≤D):
    (((M:ℚ)-2*D+1)*((M:ℚ)-2*D+2)*((M:ℚ)-2*D+3))*(M.choose (2*D-3):ℚ)=
      2*(D:ℚ)*(2*D-1)*(2*D-2)*(M.choose (2*D):ℚ):=by
  have B:=adjacent M D H (by omega)
  have C:=preceding M D H (by omega)
  have E:=previous3 M D H D0
  linear_combination (((M:ℚ)-2*D+1)*((M:ℚ)-2*D+2))*E+
    (((M:ℚ)-2*D+1)*(2*(D:ℚ)-2))*C+
    ((2*(D:ℚ)-2)*(2*(D:ℚ)-1))*B

theorem choose_four (M D:ℕ) (H:2*D≤M) (D0:2≤D):
    (((M:ℚ)-2*D+1)*((M:ℚ)-2*D+2)*((M:ℚ)-2*D+3)*((M:ℚ)-2*D+4))*(M.choose (2*D-4):ℚ)=
      2*(D:ℚ)*(2*D-1)*(2*D-2)*(2*D-3)*(M.choose (2*D):ℚ):=by
  have E:=previous4 M D H D0
  have B:=choose_three M D H D0
  linear_combination (((M:ℚ)-2*D+1)*((M:ℚ)-2*D+2)*((M:ℚ)-2*D+3))*E+
    (2*(D:ℚ)-3)*B

theorem mark_three {z:ℚ} (hz:0<z) (M D:ℕ) (H:2*D≤M) (D0:2≤D):
    coeff M D (2*D-3) z=
      R3 z M D/(((M:ℚ)-2*D+1)*((M:ℚ)-2*D+2)*((M:ℚ)-2*D+3))*coeff M D (2*D) z:=by
  have J:2*(D:ℚ)≤M:=by exact_mod_cast H
  have P:0<((M:ℚ)-2*D+1):=by linarith
  have Q:0<((M:ℚ)-2*D+2):=by linarith
  have T:0<((M:ℚ)-2*D+3):=by linarith
  have B:=choose_three M D H D0
  have E:=MellinOddKKNewtonTopFiveRatios.ratio_three hz M D
  unfold deficit at E
  rw [ite_eq_left (by omega:3≤2*D),ite_eq_left (Nat.zero_le _),Nat.sub_zero] at E
  unfold coeff
  field_simp [P.ne',Q.ne',T.ne']
  linear_combination delta (profile z M D) (2*D-3)*B+(M.choose (2*D):ℚ)*E

theorem mark_four {z:ℚ} (hz:0<z) (M D:ℕ) (H:2*D≤M) (D0:2≤D):
    coeff M D (2*D-4) z=
      R4 z M D/(((M:ℚ)-2*D+1)*((M:ℚ)-2*D+2)*((M:ℚ)-2*D+3)*((M:ℚ)-2*D+4))*
      coeff M D (2*D) z:=by
  have J:2*(D:ℚ)≤M:=by exact_mod_cast H
  have P:0<((M:ℚ)-2*D+1):=by linarith
  have Q:0<((M:ℚ)-2*D+2):=by linarith
  have T:0<((M:ℚ)-2*D+3):=by linarith
  have U:0<((M:ℚ)-2*D+4):=by linarith
  have B:=choose_four M D H D0
  have E:=MellinOddKKNewtonTopFiveRatios.ratio_four hz M D
  unfold deficit at E
  rw [ite_eq_left (by omega:4≤2*D),ite_eq_left (Nat.zero_le _),Nat.sub_zero] at E
  unfold coeff
  field_simp [P.ne',Q.ne',T.ne',U.ne']
  linear_combination delta (profile z M D) (2*D-4)*B+(M.choose (2*D):ℚ)*E

#print axioms mark_three
#print axioms mark_four
end
end AdS4CFT3.MellinOddKKPhysicalTopFiveMarks
