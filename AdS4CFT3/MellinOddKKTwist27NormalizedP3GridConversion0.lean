import AdS4CFT3.MellinOddKKTwist27NormalizedP3Grid
/-! Check literal exact normalization of the original candidate rows 0 through 3.
No original Ward-spectrum or descendant arithmetic is replayed. -/
namespace AdS4CFT3.MellinOddKKTwist27NormalizedP3GridConversion0
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKTwist27SourceGrid (next3)
open MellinOddKKNormalizedCandidateBridge (normalizeCandidate)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem row0:∀l:Fin 13,normalizeCandidate next3 3 0 l.val=grid 0 l.val:=by decide +kernel
theorem row1:∀l:Fin 12,normalizeCandidate next3 3 1 l.val=grid 1 l.val:=by decide +kernel
theorem row2:∀l:Fin 11,normalizeCandidate next3 3 2 l.val=grid 2 l.val:=by decide +kernel
theorem row3:∀l:Fin 10,normalizeCandidate next3 3 3 l.val=grid 3 l.val:=by decide +kernel
#print axioms row0
end AdS4CFT3.MellinOddKKTwist27NormalizedP3GridConversion0
