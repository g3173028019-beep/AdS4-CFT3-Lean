import AdS4CFT3.MellinOddKKSixthFiniteSource
import AdS4CFT3.MellinOddKKSixthHistoricalAnchors
import AdS4CFT3.MellinOddKKSixthFirstRadialRay
/-! # The precise CP45 names that discharge the finite physical archive inputs
No interpolation block, old or new, is evaluated in this adapter.
-/
namespace AdS4CFT3.MellinOddKKSixthArchiveInputs
theorem known {p:ℚ} (hp:1<p):MellinOddKKSixthFiniteSource.Archive p where
  lower _ _ h:=MellinOddKKFifthCompleteMatch.complete hp h
  high _ _ h q:=MellinOddKKSixthFirstRadialRay.all_prefix hp (by omega) q
  three _ _ h:=MellinOddKKSixthHistoricalAnchors.base h
  fortySeven _ _ h:=MellinOddKKSixthHistoricalAnchors.held_out h
end AdS4CFT3.MellinOddKKSixthArchiveInputs
