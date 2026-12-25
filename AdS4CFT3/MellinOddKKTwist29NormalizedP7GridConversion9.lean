import AdS4CFT3.MellinOddKKTwist29NormalizedP7Grid
import AdS4CFT3.MellinOddKKNormalizedCandidateBandBridge
/-! Exact *new* bounded normalization conversion of the original
absolute τ29 p7 candidate entries at radial indices 9–11.
This is arithmetic conversion, not historical Ward node verification. -/
namespace AdS4CFT3.MellinOddKKTwist29NormalizedP7GridConversion9
open MellinOddKKTwist29SourceGrid (next7)
open MellinOddKKTwist29NormalizedP7Grid (grid)
open MellinOddKKNormalizedCandidateBridge (normalizeCandidate)
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
theorem exact : ∀q:Fin 3,∀l:Fin 12,q.val+9+l.val≤11 →
    normalizeCandidate next7 7 (q.val+9) l.val=grid (q.val+9) l.val := by
  decide +kernel
#print axioms exact
end AdS4CFT3.MellinOddKKTwist29NormalizedP7GridConversion9
