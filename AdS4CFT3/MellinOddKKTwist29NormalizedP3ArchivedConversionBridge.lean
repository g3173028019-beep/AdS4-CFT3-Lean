import AdS4CFT3.MellinOddKKTwist29NormalizedP3GridCore
/-!
# Exact archived τ29 p3 candidate conversion reattachment

The original conversion, including the fourteen new diagonal entries,
was kernel checked in CP54. Its exact named theorem statement is the
only saved premise. The unique original candidate definitions remain
unchanged in the dependency-minimal core. Neither the historical
older grid nor the fourteen new conversion values need be evaluated
again just to certify a new actual original Ward residual.
-/
namespace AdS4CFT3.MellinOddKKTwist29NormalizedP3ArchivedConversionBridge
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKTwist29SourceGrid (next3)
open MellinOddKKNormalizedCandidateBridge (normalizeCandidate)
open MellinOddKKNormalizedTrialRows (trial locality)

/-- Exactly the independently checked original CP54
`MellinOddKKTwist29NormalizedP3Grid.conversion` export. -/
def SavedConversion : Prop :=
  ∀q l:ℕ,q+l≤13 → normalizeCandidate next3 3 q l=grid q l

theorem absolute (C:SavedConversion) (q l:ℕ) (h:q+l≤13)
    (H:trial grid 3 q l=grid q l):
    MellinOddKKClosedTrialRows.trial next3 3 q l=next3 q l:=by
  apply MellinOddKKNormalizedCandidateBridge.absolute next3 3 q l (by norm_num)
  rw [locality 3 q l (normalizeCandidate next3 3) grid,H,C q l h]
  intro i k hi hk
  apply C
  omega

#print axioms absolute
end AdS4CFT3.MellinOddKKTwist29NormalizedP3ArchivedConversionBridge
