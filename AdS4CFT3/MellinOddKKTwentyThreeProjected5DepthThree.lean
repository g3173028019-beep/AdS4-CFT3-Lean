import AdS4CFT3.MellinOddKKExecutableProjectedRows
import AdS4CFT3.MellinOddKKTwentyThreeSourceGrid
/-!
# τ23 charge 5, radial 3, spin 12: closed projected original source

The preceding exact crossing window and closed inverse prove the
equivalence to the full original Ward recursion. Only genuinely
contributing ancestor spins 12 through 18 are traversed;
there is no same-level angular inversion or archived node replay.
-/
namespace AdS4CFT3.MellinOddKKTwentyThreeProjected5DepthThree
open MellinOddKKTwentyThreeSourceGrid (next5 row5)
open MellinOddKKExecutableProjectedRows (trial)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem original:trial next5 5 3 6=row5 3:=by
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwentyThreeProjected5DepthThree
