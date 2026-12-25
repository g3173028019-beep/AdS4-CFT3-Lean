import AdS4CFT3.MellinOddKKPrunedShellPhysicalTrial
import AdS4CFT3.MellinOddKKTwist29SourceGrid
/-!
# Actual τ=29, p=11, (q,l)=(7,2) radial shells 6 through 6

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist29Charge11Depth7Band6
open MellinOddKKTwist29SourceGrid (next11)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next11 11 7 2 6 1=5342011782900566679811773/1680790112417984324356989255680:=by
  rw [←MellinOddKKPrunedShellPhysicalTrial.band_same next11 11 7 2 6 1 (by norm_num)]
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge11Depth7Band6
