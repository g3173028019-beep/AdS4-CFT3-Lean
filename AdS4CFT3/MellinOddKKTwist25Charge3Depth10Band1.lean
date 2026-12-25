import AdS4CFT3.MellinOddKKClosedRadialBands
import AdS4CFT3.MellinOddKKTwist25SourceGrid
/-!
# Actual τ=25, p=3, (q,l)=(10,1) radial shells 1 through 1

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist25Charge3Depth10Band1
open MellinOddKKTwist25SourceGrid (next3)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next3 3 10 1 1 1=443954456594146006076137897736332695/3084218699081097830227044785917831965310976:=by
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist25Charge3Depth10Band1
