import AdS4CFT3.MellinOddKKEvenBandPivot
import AdS4CFT3.MellinOddKKTwentyThreeSourceGrid
/-!
# τ23 charge 3, radial 8, spin 4: closed projected original source

The preceding exact crossing window and closed inverse prove the
equivalence to the full original Ward recursion. Only genuinely
contributing ancestor spins 4 through 20 are traversed;
there is no same-level angular inversion or archived node replay.
-/
namespace AdS4CFT3.MellinOddKKTwentyThreeProjected3DepthEight
open MellinOddKKTwentyThreeSourceGrid (next3 row3)
open MellinOddKKExecutableProjectedRows (trial)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem original:trial next3 3 8 2=row3 8:=by
  rw [←MellinOddKKEvenBandPivot.same next3 3 8 2 (by norm_num)]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwentyThreeProjected3DepthEight
