import AdS4CFT3.MellinOddKKClosedRadialBands
import AdS4CFT3.MellinOddKKTwist25SourceGrid
/-!
# Actual τ=25, p=3, (q,l)=(11,0) radial shells 0 through 0

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist25Charge3Depth11Band0
open MellinOddKKTwist25SourceGrid (next3)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next3 3 11 0 0 1=420027492645438707041235099390151461679/1756903151797982514004334440549622137382502400:=by
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist25Charge3Depth11Band0
