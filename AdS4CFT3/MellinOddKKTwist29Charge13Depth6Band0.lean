import AdS4CFT3.MellinOddKKPrunedShellPhysicalTrial
import AdS4CFT3.MellinOddKKTwist29SourceGrid
/-!
# Actual τ=29, p=13, (q,l)=(6,2) radial shells 0 through 0

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist29Charge13Depth6Band0
open MellinOddKKTwist29SourceGrid (next13)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next13 13 6 2 0 1=213180200579150655425314874528435/5916983590887595427318451724942835712:=by
  rw [←MellinOddKKPrunedShellPhysicalTrial.band_same next13 13 6 2 0 1 (by norm_num)]
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge13Depth6Band0
