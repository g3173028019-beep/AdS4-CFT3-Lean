import AdS4CFT3.MellinOddKKTwist27NormalizedP3Grid
/-! Check literal exact normalization of the original candidate rows 4 through 7.
No original Ward-spectrum or descendant arithmetic is replayed. -/
namespace AdS4CFT3.MellinOddKKTwist27NormalizedP3GridConversion4
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKTwist27SourceGrid (next3)
open MellinOddKKNormalizedCandidateBridge (normalizeCandidate)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem row4:∀l:Fin 9,normalizeCandidate next3 3 4 l.val=grid 4 l.val:=by decide +kernel
theorem row5:∀l:Fin 8,normalizeCandidate next3 3 5 l.val=grid 5 l.val:=by decide +kernel
theorem row6:∀l:Fin 7,normalizeCandidate next3 3 6 l.val=grid 6 l.val:=by decide +kernel
theorem row7:∀l:Fin 6,normalizeCandidate next3 3 7 l.val=grid 7 l.val:=by decide +kernel
#print axioms row4
end AdS4CFT3.MellinOddKKTwist27NormalizedP3GridConversion4
