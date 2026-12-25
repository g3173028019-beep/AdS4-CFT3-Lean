import AdS4CFT3.MellinOddKKFourthRadialMarkedData
/-!
# Actual sixth-depth Newton marker: degree-twelve original profile

A single denominator is factored out of the exact finite
difference of the original Pochhammer profile. This is the
genuine Mack column, not a polynomial fitted at sample spins.
The subsequent fixed finite differences are verified separately.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialMarkedData
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKBandLimitedDescendant (coeff)
open MellinOddKKDescendantColumnMarker (delta)
open MellinOddKKDescendantColumnProfile (profile)
noncomputable section

def momentNumerator (A J:ℚ) (j:ℕ):ℚ:=
  ∑k∈range (j+1),(-1:ℚ)^(j-k)*(j.choose k:ℚ)*poch (A+k) 6*poch (A+J-k) 6

def diffNum (A J:ℚ):ℕ→ℚ
  | 0=>A*(A + 1)*(A + 2)*(A + 3)*(A + 4)*(A + 5)*(A + J)*(A + J + 1)*(A + J + 2)*(A + J + 3)*(A + J + 4)*(A + J + 5)
  | 1=>6*(A + 1)*(A + 2)*(A + 3)*(A + 4)*(A + 5)*(A + J)*(J - 1)*(A + J + 1)*(A + J + 2)*(A + J + 3)*(A + J + 4)
  | 2=>-6*(A + 2)*(A + 3)*(A + 4)*(A + 5)*(A + J)*(A + J + 1)*(A + J + 2)*(A + J + 3)*(2*A^2 + 2*A*J + 10*A - 5*J^2 + 27*J - 22)
  | 3=>-60*(A + 3)*(A + 4)*(A + 5)*(A + J)*(J - 3)*(A + J + 1)*(A + J + 2)*(3*A^2 + 3*A*J + 15*A - 2*J^2 + 24*J - 22)
  | 4=>360*(A + 4)*(A + 5)*(A + J)*(A + J + 1)*(A^4 + 2*A^3*J + 10*A^3 - 3*A^2*J^2 + 51*A^2*J - 43*A^2 - 4*A*J^3 + 21*A*J^2 + 137*A*J - 340*A + J^4 - 34*J^3 + 269*J^2 - 632*J + 396)
  | 5=>720*(A + 5)*(A + J)*(J - 5)*(10*A^4 + 20*A^3*J + 100*A^3 + 300*A^2*J - 70*A^2 - 10*A*J^3 + 150*A*J^2 + 680*A*J - 1600*A + J^4 - 70*J^3 + 935*J^2 - 2450*J + 1584)
  | 6=>-720*(20*A^6 + 60*A^5*J + 300*A^5 - 30*A^4*J^2 + 2010*A^4*J - 2080*A^4 - 160*A^3*J^3 + 2220*A^3*J^2 + 8440*A^3*J - 33300*A^3 - 60*A^2*J^4 - 1200*A^2*J^3 + 29430*A^2*J^2 - 77670*A^2*J - 13420*A^2 + 30*A*J^5 - 1560*A*J^4 + 12610*A*J^3 + 28680*A*J^2 - 309520*A*J + 380400*A - J^6 + 201*J^5 - 7375*J^4 + 85035*J^3 - 370624*J^2 + 625404*J - 332640)
  | 7=>-30240*(J - 7)*(10*A^4 + 20*A^3*J + 100*A^3 + 360*A^2*J - 430*A^2 - 10*A*J^3 + 210*A*J^2 + 620*A*J - 3400*A + J^4 - 88*J^3 + 1589*J^2 - 6782*J + 7920)
  | 8=>604800*(A^4 + 2*A^3*J + 10*A^3 - 3*A^2*J^2 + 87*A^2*J - 259*A^2 - 4*A*J^3 + 57*A*J^2 + 101*A*J - 1420*A + J^4 - 58*J^3 + 899*J^2 - 4802*J + 7920)
  | 9=>3628800*(J - 9)*(3*A^2 + 3*A*J + 15*A - 2*J^2 + 57*J - 220)
  | 10=>-10886400*(2*A^2 + 2*A*J + 10*A - 5*J^2 + 115*J - 550)
  | 11=>-239500800*(J - 11)
  | 12=>479001600
  | _=>0

theorem delta_exact (A:ℚ) (J j:ℕ):
    delta (profile A J 6) j=momentNumerator A J j/(poch A 6)^2:=by
  unfold delta profile momentNumerator
  simp only [←mul_div_assoc]
  rw [←sum_div]
  congr 1
  apply sum_congr rfl
  intro k hk
  ring

def closedCoeff (A J:ℚ) (j:ℕ):ℚ:=
    (∏i∈range j,(J-i))/(j.factorial:ℚ)*diffNum A J j/(poch A 6)^2

#print axioms delta_exact
end
end AdS4CFT3.MellinOddKKSixthRadialMarkedData
