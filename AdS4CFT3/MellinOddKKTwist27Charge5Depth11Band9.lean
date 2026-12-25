import AdS4CFT3.MellinOddKKPrunedShellPhysicalTrial
import AdS4CFT3.MellinOddKKClosedRadialBands
import AdS4CFT3.MellinOddKKTwist27SourceGrid
/-!
# Actual τ=27, p=5, (q,l)=(11,0) radial shells 9 through 10

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist27Charge5Depth11Band9
open MellinOddKKTwist27SourceGrid (next5)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next5 5 11 0 9 2=194395760080071028819425648289/6518023660850994532338576666918912000:=by
  rw [←MellinOddKKPrunedShellPhysicalTrial.band_same next5 5 11 0 9 2 (by norm_num)]
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge5Depth11Band9
