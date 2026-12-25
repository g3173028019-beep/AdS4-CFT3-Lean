import AdS4CFT3.MellinOddKKFiniteTwistCutFrameCore
/-!
# The original through-seven consistency checks

The original independent tree and loop definitions are re-exported
unchanged by the dependency-minimal core. Historical verification
proofs and public theorem names below are unchanged.
-/
namespace AdS4CFT3.MellinOddKKFiniteTwistCutFrame
open Finset
theorem inverted_through_seven:∀m:Fin 8,
    0<poles m.val (fun _=>1) ∧ projected m.val=spinZeroForm m.val ∧ loop m.val=aggregate m.val:=by
  decide +kernel
theorem positive_through_seven:∀m:Fin 8,0<loop m.val:=by decide +kernel
#print axioms inverted_through_seven
end AdS4CFT3.MellinOddKKFiniteTwistCutFrame
