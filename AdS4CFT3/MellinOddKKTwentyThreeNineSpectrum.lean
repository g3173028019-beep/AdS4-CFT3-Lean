import AdS4CFT3.MellinOddKKPhysicalDiagonalGraft
import AdS4CFT3.MellinOddKKSixthTriangle
import AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthZero
import AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthOne
import AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthTwo
import AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthThree
import AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthFour
import AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthFive
import AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthSix
import AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthSeven
/-!
# The full new physical charge-nine triangle at τ=23

The eight new tree-source receipts contain all lower radial and
angular ancestors. The previous all-charge sixth-diagonal spectrum
is consumed via its exact theorem statement, and the finite literal
grid is checked against its known rational formula. No prior
physical Mack sample is repeated in that literal conversion.
-/
namespace AdS4CFT3.MellinOddKKTwentyThreeNineSpectrum
open MellinOddKKTwentyThreeSourceGrid (next9 row9 atNine)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKHigherRowCertificate (trial)
open MellinOddKKPhysicalDiagonalGraft (diagonal)
open MellinOddKKSixthTriangle (table)

theorem source (q:Fin 8):trial next9 9 q.val (7-q.val)=row9 q.val:=by
  fin_cases q
  · exact MellinOddKKTwentyThreeCharge9DepthZero.original
  · exact MellinOddKKTwentyThreeCharge9DepthOne.original
  · exact MellinOddKKTwentyThreeCharge9DepthTwo.original
  · exact MellinOddKKTwentyThreeCharge9DepthThree.original
  · exact MellinOddKKTwentyThreeCharge9DepthFour.original
  · exact MellinOddKKTwentyThreeCharge9DepthFive.original
  · exact MellinOddKKTwentyThreeCharge9DepthSix.original
  · exact MellinOddKKTwentyThreeCharge9DepthSeven.original

theorem literal : ∀q l:Fin 7,q.val+l.val≤6→table 9 q.val l.val=atNine q.val l.val:=by
  decide +kernel

theorem physical (old:∀q l,q+l≤6→spectrum 9 q l=table 9 q l)
    (q l:ℕ) (bound:q+l≤7):spectrum 9 q l=next9 q l:=by
  apply diagonal (D:=7) _ _ q l bound
  · intro i j lo
    unfold next9 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_right (by omega)]
    have E:=old i j (by omega)
    rw [show ((9:ℕ):ℚ)=9 by norm_num]
    rw [E]
    exact literal ⟨i,by omega⟩ ⟨j,by omega⟩ (show i+j≤6 by omega)
  · intro i
    have H:=source i
    unfold next9 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_left (by have:=i.isLt;omega)]
    exact H

#print axioms physical
end AdS4CFT3.MellinOddKKTwentyThreeNineSpectrum
