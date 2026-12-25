import AdS4CFT3.MellinOddKKTwentyThreeCandidateMeasure
import AdS4CFT3.MellinOddKKTwentyThreeSourceGrid
import AdS4CFT3.MellinOddKKFiniteTwistCutFrame
/-!
# New τ23 arithmetic against the actual ACR one-loop input

The candidate source grid is evaluated with the same original
absolute Einstein, independent R⁴ and generalized-free weights
as the lower twists. The eleven rational strengths are compared
entry by entry. The loop is separately evaluated from the published
quartic via its original alternating finite pole inversion.
This does not replace the actual tree-source residual checks.
-/
namespace AdS4CFT3.MellinOddKKTwentyThreePublishedMeasureBridge
open Finset
open MellinOddKKTwentyThreeSourceGrid (next3 next5 next7 next9)
open MellinOddKKFiniteTwistCutFrame (tree loop)
open MellinOddKKTwentyThreeCandidateMeasure (mass originalLoop total)

def readout (b q l:ℕ):ℚ:=
  if b=0 then next3 q l else if b=1 then next5 q l else
    if b=2 then next7 q l else if b=3 then next9 q l else
      MellinOddKKSixthTriangle.table (2*b+3) q l

def scalar (b q:ℕ):ℚ:=readout b q 0

theorem entry:∀b:Fin 11,tree scalar 10 b.val=mass b.val:=by decide +kernel

theorem cut_value:loop 10=originalLoop:=by decide +kernel

theorem optical:∑b∈range 11,tree scalar 10 b=loop 10:=by
  rw [cut_value,←total];apply sum_congr rfl;intro b hb
  exact entry ⟨b,mem_range.mp hb⟩

/-- The complete physical readout can consume the exact original
source theorem without repeating a single arithmetic mass check. -/
theorem lift (O:ℕ→ℕ→ℚ) (h:∀b:Fin 11,O b (10-b.val)=scalar b (10-b.val)):
    ∑b∈range 11,tree O 10 b=loop 10:=by
  rw [←optical];apply sum_congr rfl;intro b hb
  unfold tree;rw [h ⟨b,mem_range.mp hb⟩]

#print axioms entry
#print axioms optical
end AdS4CFT3.MellinOddKKTwentyThreePublishedMeasureBridge
