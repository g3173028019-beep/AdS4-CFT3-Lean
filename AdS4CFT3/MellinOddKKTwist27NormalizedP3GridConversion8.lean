import AdS4CFT3.MellinOddKKTwist27NormalizedP3Grid
/-! Check literal exact normalization of the original candidate rows 8 through 12.
No original Ward-spectrum or descendant arithmetic is replayed. -/
namespace AdS4CFT3.MellinOddKKTwist27NormalizedP3GridConversion8
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKTwist27SourceGrid (next3)
open MellinOddKKNormalizedCandidateBridge (normalizeCandidate)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem row8:∀l:Fin 5,normalizeCandidate next3 3 8 l.val=grid 8 l.val:=by decide +kernel
theorem row9:∀l:Fin 4,normalizeCandidate next3 3 9 l.val=grid 9 l.val:=by decide +kernel
theorem row10:∀l:Fin 3,normalizeCandidate next3 3 10 l.val=grid 10 l.val:=by decide +kernel
theorem row11:∀l:Fin 2,normalizeCandidate next3 3 11 l.val=grid 11 l.val:=by decide +kernel
theorem row12:∀l:Fin 1,normalizeCandidate next3 3 12 l.val=grid 12 l.val:=by decide +kernel
#print axioms row8
end AdS4CFT3.MellinOddKKTwist27NormalizedP3GridConversion8
