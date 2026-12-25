import AdS4CFT3.MellinOddKKClosedRadialBands
import AdS4CFT3.MellinOddKKTwist25SourceGrid
/-!
# Actual τ=25, p=3, (q,l)=(11,0) radial shells 9 through 10

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist25Charge3Depth11Band9
open MellinOddKKTwist25SourceGrid (next3)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next3 3 11 0 9 2=42479677465799779168732970091/15050722769493519951200701924979507200:=by
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist25Charge3Depth11Band9
