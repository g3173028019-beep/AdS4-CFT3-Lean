import AdS4CFT3.MellinOddKKPrunedShellPhysicalTrial
import AdS4CFT3.MellinOddKKTwist29SourceGrid
/-!
# Actual τ=29, p=15, (q,l)=(6,1) radial shells 1 through 1

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist29Charge15Depth6Band1
open MellinOddKKTwist29SourceGrid (next15)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next15 15 6 1 1 1=192955252125820696091672066595/44281968831455514294078782046208:=by
  rw [←MellinOddKKPrunedShellPhysicalTrial.band_same next15 15 6 1 1 1 (by norm_num)]
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge15Depth6Band1
