import AdS4CFT3.MellinOddKKTwentyOneAssembledSources
import AdS4CFT3.MellinOddKKTwentyThreeProjected3DepthZero
import AdS4CFT3.MellinOddKKTwentyThreeProjected3DepthOne
import AdS4CFT3.MellinOddKKTwentyThreeProjected3DepthTwo
import AdS4CFT3.MellinOddKKTwentyThreeProjected3DepthThree
import AdS4CFT3.MellinOddKKTwentyThreeProjected3DepthFour
import AdS4CFT3.MellinOddKKTwentyThreeProjected3DepthFive
import AdS4CFT3.MellinOddKKTwentyThreeProjected3DepthSix
import AdS4CFT3.MellinOddKKTwentyThreeProjected3DepthSeven
import AdS4CFT3.MellinOddKKTwentyThreeProjected3DepthEight
import AdS4CFT3.MellinOddKKTwentyThreeProjected3DepthNine
import AdS4CFT3.MellinOddKKTwentyThreeProjected3DepthTen
/-!
# τ23 charge 3 complete source through the exact projected recursion

Only the 11 new radial-level equations on diagonal 10 occur.
The prior τ21 actual spectrum is read once from its completed
source proof, and the narrow width ancestor induction supplies the
full physical triangle without any new angular source replay.
-/
namespace AdS4CFT3.MellinOddKKTwentyThreeProjected3Spectrum
open MellinOddKKTwentyThreeSourceGrid (next3 row3)
open MellinOddKKTwentyOneAssembledSources (Earlier)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKExecutableProjectedRows (trial advance)

theorem source (q:Fin 11):trial next3 3 q.val (10-q.val)=row3 q.val:=by
  fin_cases q
  · exact MellinOddKKTwentyThreeProjected3DepthZero.original
  · exact MellinOddKKTwentyThreeProjected3DepthOne.original
  · exact MellinOddKKTwentyThreeProjected3DepthTwo.original
  · exact MellinOddKKTwentyThreeProjected3DepthThree.original
  · exact MellinOddKKTwentyThreeProjected3DepthFour.original
  · exact MellinOddKKTwentyThreeProjected3DepthFive.original
  · exact MellinOddKKTwentyThreeProjected3DepthSix.original
  · exact MellinOddKKTwentyThreeProjected3DepthSeven.original
  · exact MellinOddKKTwentyThreeProjected3DepthEight.original
  · exact MellinOddKKTwentyThreeProjected3DepthNine.original
  · exact MellinOddKKTwentyThreeProjected3DepthTen.original

theorem physical (old:Earlier) (q l:ℕ) (bound:q+l≤10):
    spectrum 3 q l=next3 q l:=by
  apply advance (D:=10) (by norm_num) _ _ q l bound
  · intro i j lo
    unfold next3 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_right (by omega)]
    exact MellinOddKKTwentyOneAssembledSources.spectrum3 old i j (by omega)
  · intro i
    have H:=source i
    unfold next3 MellinOddKKTwentyOneSourceGrid.insert
    rw [ite_eq_left (by have:=i.isLt;omega)]
    exact H

#print axioms physical
end AdS4CFT3.MellinOddKKTwentyThreeProjected3Spectrum
