import AdS4CFT3.MellinOddKKTwist29NormalizedP5Grid
import AdS4CFT3.MellinOddKKNormalizedCandidateBandBridge
/-! Exact *new* bounded normalization conversion of the original
absolute τ29 p5 candidate entries at radial indices 12–12.
This is arithmetic conversion, not historical Ward node verification. -/
namespace AdS4CFT3.MellinOddKKTwist29NormalizedP5GridConversion12
open MellinOddKKTwist29SourceGrid (next5)
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKNormalizedCandidateBridge (normalizeCandidate)
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
theorem exact : ∀q:Fin 1,∀l:Fin 13,q.val+12+l.val≤12 →
    normalizeCandidate next5 5 (q.val+12) l.val=grid (q.val+12) l.val := by
  decide +kernel
#print axioms exact
end AdS4CFT3.MellinOddKKTwist29NormalizedP5GridConversion12
