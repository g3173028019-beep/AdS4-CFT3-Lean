import AdS4CFT3.MellinOddKKExecutableProjectedRows
import AdS4CFT3.MellinOddKKTwentyThreeSourceGrid
/-!
# τ23 charge 5, radial 8, spin 2: closed projected original source

The preceding exact crossing window and closed inverse prove the
equivalence to the full original Ward recursion. Only genuinely
contributing ancestor spins 2 through 18 are traversed;
there is no same-level angular inversion or archived node replay.
-/
namespace AdS4CFT3.MellinOddKKTwentyThreeProjected5DepthEight
open MellinOddKKTwentyThreeSourceGrid (next5 row5)
open MellinOddKKExecutableProjectedRows (trial)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem original:trial next5 5 8 1=row5 8:=by
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwentyThreeProjected5DepthEight
