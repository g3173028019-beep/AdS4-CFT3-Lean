import AdS4CFT3.MellinOddKKClosedRadialBands
import AdS4CFT3.MellinOddKKTwist25SourceGrid
/-!
# Actual τ=25, p=5, (q,l)=(9,1) radial shells 4 through 5

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist25Charge5Depth9Band4
open MellinOddKKTwist25SourceGrid (next5)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next5 5 9 1 4 2=119482824755571500392045759497651/27091669390014921440293961214910791680:=by
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist25Charge5Depth9Band4
