import AdS4CFT3.MellinOddKKFourthRadialMarkedData
/-!
# Actual fifth-depth Newton marker: degree-ten original profile

A single denominator is factored out of the exact finite
difference of the original Pochhammer profile. This is the
genuine Mack column, not a polynomial fitted at sample spins.
The subsequent fixed finite differences are verified separately.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialMarkedData
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKBandLimitedDescendant (coeff)
open MellinOddKKDescendantColumnMarker (delta)
open MellinOddKKDescendantColumnProfile (profile)
noncomputable section

def momentNumerator (A J:ℚ) (j:ℕ):ℚ:=
  ∑k∈range (j+1),(-1:ℚ)^(j-k)*(j.choose k:ℚ)*poch (A+k) 5*poch (A+J-k) 5

def diffNum (A J:ℚ):ℕ→ℚ
  | 0=>A*(A + 1)*(A + 2)*(A + 3)*(A + 4)*(A + J)*(A + J + 1)*(A + J + 2)*(A + J + 3)*(A + J + 4)
  | 1=>5*(A + 1)*(A + 2)*(A + 3)*(A + 4)*(A + J)*(J - 1)*(A + J + 1)*(A + J + 2)*(A + J + 3)
  | 2=>-10*(A + 2)*(A + 3)*(A + 4)*(A + J)*(A + J + 1)*(A + J + 2)*(A^2 + A*J + 4*A - 2*J^2 + 11*J - 9)
  | 3=>-60*(A + 3)*(A + 4)*(A + J)*(J - 3)*(A + J + 1)*(2*A^2 + 2*A*J + 8*A - J^2 + 13*J - 12)
  | 4=>120*(A + 4)*(A + J)*(2*A^4 + 4*A^3*J + 16*A^3 - 4*A^2*J^2 + 80*A^2*J - 74*A^2 - 6*A*J^3 + 40*A*J^2 + 150*A*J - 424*A + J^4 - 40*J^3 + 335*J^2 - 800*J + 504)
  | 5=>120*(J - 5)*(30*A^4 + 60*A^3*J + 240*A^3 + 10*A^2*J^2 + 710*A^2*J - 270*A^2 - 20*A*J^3 + 390*A*J^2 + 1130*A*J - 3000*A + J^4 - 110*J^3 + 1735*J^2 - 4650*J + 3024)
  | 6=>-3600*(2*A^4 + 4*A^3*J + 16*A^3 - 4*A^2*J^2 + 108*A^2*J - 214*A^2 - 6*A*J^3 + 68*A*J^2 + 122*A*J - 984*A + J^4 - 54*J^3 + 671*J^2 - 2634*J + 3024)
  | 7=>-50400*(J - 7)*(2*A^2 + 2*A*J + 8*A - J^2 + 25*J - 72)
  | 8=>201600*(A^2 + A*J + 4*A - 2*J^2 + 38*J - 144)
  | 9=>1814400*(J - 9)
  | 10=>-3628800
  | _=>0

theorem delta_exact (A:ℚ) (J j:ℕ):
    delta (profile A J 5) j=momentNumerator A J j/(poch A 5)^2:=by
  unfold delta profile momentNumerator
  simp only [←mul_div_assoc]
  rw [←sum_div]
  congr 1
  apply sum_congr rfl
  intro k hk
  ring

def closedCoeff (A J:ℚ) (j:ℕ):ℚ:=
    (∏i∈range j,(J-i))/(j.factorial:ℚ)*diffNum A J j/(poch A 5)^2

#print axioms delta_exact
end
end AdS4CFT3.MellinOddKKFifthRadialMarkedData
