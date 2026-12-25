import AdS4CFT3.MellinOddKKTwentyOneAssembledSources
import AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthZero
import AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthOne
import AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthTwo
import AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthThree
import AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthFour
import AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthFive
import AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthSix
import AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthSeven
import AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthEight
/-!
# The τ23 charge-seven diagonal attaches directly to the verified τ21 shell

No old source is sampled again: the earlier charge-seven spectrum
is already known on q+l≤7. The new independent source evidence adds
only q+l=8, including the scalar endpoint with all descendants.
-/
namespace AdS4CFT3.MellinOddKKTwentyThreeSevenSpectrum
open MellinOddKKTwentyThreeSourceGrid (next7 row7)
open MellinOddKKTwentyOneAssembledSources (Earlier)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKHigherRowCertificate (trial)
open MellinOddKKPhysicalDiagonalGraft (diagonal)
theorem source (q:Fin 9):trial next7 7 q.val (8-q.val)=row7 q.val:=by
  fin_cases q
  · exact MellinOddKKTwentyThreeCharge7DepthZero.original
  · exact MellinOddKKTwentyThreeCharge7DepthOne.original
  · exact MellinOddKKTwentyThreeCharge7DepthTwo.original
  · exact MellinOddKKTwentyThreeCharge7DepthThree.original
  · exact MellinOddKKTwentyThreeCharge7DepthFour.original
  · exact MellinOddKKTwentyThreeCharge7DepthFive.original
  · exact MellinOddKKTwentyThreeCharge7DepthSix.original
  · exact MellinOddKKTwentyThreeCharge7DepthSeven.original
  · exact MellinOddKKTwentyThreeCharge7DepthEight.original

theorem physical (old:Earlier) (q l:ℕ) (bound:q+l≤8):
    spectrum 7 q l=next7 q l:=by
  apply diagonal (D:=8) _ _ q l bound
  · intro i j lo
    unfold next7 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_right (by omega)]
    exact MellinOddKKTwentyOneAssembledSources.spectrum7 old i j (by omega)
  · intro i
    have H:=source i
    unfold next7 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_left (by have:=i.isLt;omega)]
    exact H

#print axioms physical
end AdS4CFT3.MellinOddKKTwentyThreeSevenSpectrum
