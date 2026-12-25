import AdS4CFT3.MellinOddKKThirdRadialMarkedCoefficients
/-!
# Actual fourth-depth Newton marker: degree-eight original profile

A single denominator is factored out of the exact finite
difference of the original Pochhammer profile. This is the
genuine Mack column, not a polynomial fitted at sample spins.
The subsequent fixed finite differences are verified separately.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialMarkedData
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKBandLimitedDescendant (coeff)
open MellinOddKKDescendantColumnMarker (delta)
open MellinOddKKDescendantColumnProfile (profile)
noncomputable section

def momentNumerator (A J:ℚ) (j:ℕ):ℚ:=
  ∑k∈range (j+1),(-1:ℚ)^(j-k)*(j.choose k:ℚ)*poch (A+k) 4*poch (A+J-k) 4

def diffNum (A J:ℚ):ℕ→ℚ
  | 0=>A*(A + 1)*(A + 2)*(A + 3)*(A + J)*(A + J + 1)*(A + J + 2)*(A + J + 3)
  | 1=>4*(A + 1)*(A + 2)*(A + 3)*(A + J)*(J - 1)*(A + J + 1)*(A + J + 2)
  | 2=>-4*(A + 2)*(A + 3)*(A + J)*(A + J + 1)*(2*A^2 + 2*A*J + 6*A - 3*J^2 + 17*J - 14)
  | 3=>-24*(A + 3)*(A + J)*(J - 3)*(3*A^2 + 3*A*J + 9*A - J^2 + 15*J - 14)
  | 4=>24*(6*A^4 + 12*A^3*J + 36*A^3 - 6*A^2*J^2 + 174*A^2*J - 174*A^2 - 12*A*J^3 + 102*A*J^2 + 186*A*J - 684*A + J^4 - 58*J^3 + 539*J^2 - 1322*J + 840)
  | 5=>480*(J - 5)*(3*A^2 + 3*A*J + 9*A - J^2 + 22*J - 42)
  | 6=>-1440*(2*A^2 + 2*A*J + 6*A - 3*J^2 + 45*J - 126)
  | 7=>-20160*(J - 7)
  | 8=>40320
  | _=>0

theorem delta_exact (A:ℚ) (J j:ℕ):
    delta (profile A J 4) j=momentNumerator A J j/(poch A 4)^2:=by
  unfold delta profile momentNumerator
  simp only [←mul_div_assoc]
  rw [←sum_div]
  congr 1
  apply sum_congr rfl
  intro k hk
  ring

theorem choose_cast {J j:ℕ} (H:j≤J):
    (J.choose j:ℚ)=(∏i∈range j,((J:ℚ)-i))/(j.factorial:ℚ):=by
  rw [MellinOddKKSecondRadialMarkedCoefficients.choose_general,Nat.descFactorial_eq_prod_range,
    Nat.cast_prod]
  congr 1
  apply prod_congr rfl
  intro i hi
  exact Nat.cast_sub (by have:=mem_range.mp hi;omega)

def closedCoeff (A J:ℚ) (j:ℕ):ℚ:=
    (∏i∈range j,(J-i))/(j.factorial:ℚ)*diffNum A J j/(poch A 4)^2

#print axioms delta_exact
#print axioms choose_cast
end
end AdS4CFT3.MellinOddKKFourthRadialMarkedData
