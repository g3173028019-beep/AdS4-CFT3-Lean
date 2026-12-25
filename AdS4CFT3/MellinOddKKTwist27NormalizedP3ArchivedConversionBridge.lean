import AdS4CFT3.MellinOddKKTwist27NormalizedP3Grid
/-!
# Reattach the saved exact p=3 normalized candidate conversion

The literal finite candidate conversion and its original absolute
bridge were independently checked in CP54. Cloud artifacts were
reset, so this new bridge accepts precisely the archived conversion
statement as a hypothesis instead of replaying its 91 arithmetic
entries. It implies the original absolute Ward equation from the
new dimensionless residual. The archived statement is neither an
axiom nor an assertion that the candidate is physically correct.
-/
namespace AdS4CFT3.MellinOddKKTwist27NormalizedP3ArchivedConversionBridge
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKTwist27SourceGrid (next3)
open MellinOddKKNormalizedCandidateBridge (normalizeCandidate)
open MellinOddKKNormalizedTrialRows (trial locality)

/-- Exactly the independently checked CP54
Twist27NormalizedP3GridBridge.conversion export. -/
def SavedConversion : Prop:=∀ q l:ℕ,q+l≤12→normalizeCandidate next3 3 q l=grid q l

theorem absolute (C:SavedConversion) (q l:ℕ) (h:q+l≤12)
    (H:trial grid 3 q l=grid q l):
    MellinOddKKClosedTrialRows.trial next3 3 q l=next3 q l:=by
  apply MellinOddKKNormalizedCandidateBridge.absolute next3 3 q l (by norm_num)
  rw [locality 3 q l (normalizeCandidate next3 3) grid,H,C q l h]
  intro i k hi hk
  apply C
  omega

#print axioms absolute
end AdS4CFT3.MellinOddKKTwist27NormalizedP3ArchivedConversionBridge
