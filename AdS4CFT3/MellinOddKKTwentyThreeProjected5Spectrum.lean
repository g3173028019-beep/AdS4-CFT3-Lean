import AdS4CFT3.MellinOddKKTwentyOneAssembledSources
import AdS4CFT3.MellinOddKKTwentyThreeProjected5DepthZero
import AdS4CFT3.MellinOddKKTwentyThreeProjected5DepthOne
import AdS4CFT3.MellinOddKKTwentyThreeProjected5DepthTwo
import AdS4CFT3.MellinOddKKTwentyThreeProjected5DepthThree
import AdS4CFT3.MellinOddKKTwentyThreeProjected5DepthFour
import AdS4CFT3.MellinOddKKTwentyThreeProjected5DepthFive
import AdS4CFT3.MellinOddKKTwentyThreeProjected5DepthSix
import AdS4CFT3.MellinOddKKTwentyThreeProjected5DepthSeven
import AdS4CFT3.MellinOddKKTwentyThreeProjected5DepthEight
import AdS4CFT3.MellinOddKKTwentyThreeProjected5DepthNine
/-!
# τ23 charge 5 complete source through the exact projected recursion

Only the 10 new radial-level equations on diagonal 9 occur.
The prior τ21 actual spectrum is read once from its completed
source proof, and the narrow width ancestor induction supplies the
full physical triangle without any new angular source replay.
-/
namespace AdS4CFT3.MellinOddKKTwentyThreeProjected5Spectrum
open MellinOddKKTwentyThreeSourceGrid (next5 row5)
open MellinOddKKTwentyOneAssembledSources (Earlier)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKExecutableProjectedRows (trial advance)

theorem source (q:Fin 10):trial next5 5 q.val (9-q.val)=row5 q.val:=by
  fin_cases q
  · exact MellinOddKKTwentyThreeProjected5DepthZero.original
  · exact MellinOddKKTwentyThreeProjected5DepthOne.original
  · exact MellinOddKKTwentyThreeProjected5DepthTwo.original
  · exact MellinOddKKTwentyThreeProjected5DepthThree.original
  · exact MellinOddKKTwentyThreeProjected5DepthFour.original
  · exact MellinOddKKTwentyThreeProjected5DepthFive.original
  · exact MellinOddKKTwentyThreeProjected5DepthSix.original
  · exact MellinOddKKTwentyThreeProjected5DepthSeven.original
  · exact MellinOddKKTwentyThreeProjected5DepthEight.original
  · exact MellinOddKKTwentyThreeProjected5DepthNine.original

theorem physical (old:Earlier) (q l:ℕ) (bound:q+l≤9):
    spectrum 5 q l=next5 q l:=by
  apply advance (D:=9) (by norm_num) _ _ q l bound
  · intro i j lo
    unfold next5 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_right (by omega)]
    exact MellinOddKKTwentyOneAssembledSources.spectrum5 old i j (by omega)
  · intro i
    have H:=source i
    unfold next5 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_left (by have:=i.isLt;omega)]
    exact H

#print axioms physical
end AdS4CFT3.MellinOddKKTwentyThreeProjected5Spectrum
