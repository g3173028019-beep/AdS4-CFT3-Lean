import AdS4CFT3.MellinOddKKClosedRadialBands
import AdS4CFT3.MellinOddKKTwist27SourceGrid
/-!
# Actual τ=27, p=13, (q,l)=(7,0) radial shells 0 through 0

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist27Charge13Depth7Band0
open MellinOddKKTwist27SourceGrid (next13)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next13 13 7 0 0 1=265007976803328601002956593627537/77216596637598998126269623277977600:=by
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge13Depth7Band0
