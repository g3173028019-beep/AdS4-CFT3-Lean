import AdS4CFT3.MellinOddKKPrunedShellPhysicalTrial
import AdS4CFT3.MellinOddKKTwist29SourceGrid
/-!
# Actual τ=29, p=11, (q,l)=(8,1) radial shells 0 through 0

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist29Charge11Depth8Band0
open MellinOddKKTwist29SourceGrid (next11)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next11 11 8 1 0 1=26972681204551469666789736699408122573/910742114309418688172856089503201272791040:=by
  rw [←MellinOddKKPrunedShellPhysicalTrial.band_same next11 11 8 1 0 1 (by norm_num)]
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge11Depth8Band0
