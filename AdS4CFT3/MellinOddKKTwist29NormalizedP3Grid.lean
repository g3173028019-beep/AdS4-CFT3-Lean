import AdS4CFT3.MellinOddKKTwist29NormalizedP3GridCore
import AdS4CFT3.MellinOddKKTwist27NormalizedP3GridBridge
import AdS4CFT3.MellinOddKKTwist29SourceGrid
/-!
# Extend the exact dimensionless p=3 candidate data to τ=29

Only the new diagonal is converted. The old finite normalized
candidate conversion is a previously verified arithmetic fact,
not a new original Ward replay. New τ29 physical residuals and
the cut remain separate obligations.
-/
namespace AdS4CFT3.MellinOddKKTwist29NormalizedP3Grid
open MellinOddKKTwentyOneSourceGrid (insert)
open MellinOddKKTwist29SourceGrid (next3)
open MellinOddKKNormalizedCandidateBridge (normalizeCandidate)
open MellinOddKKNormalizedTrialRows (trial locality)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 140000 in
theorem edge:∀q:Fin 14,normalizeCandidate next3 3 q.val (13-q.val)=grid q.val (13-q.val):=by
  decide +kernel

theorem conversion (q l:ℕ) (h:q+l≤13):
    normalizeCandidate next3 3 q l=grid q l:=by
  by_cases H:q+l=13
  · have E:=edge ⟨q,by omega⟩
    change normalizeCandidate next3 3 q (13-q)=grid q (13-q) at E
    rwa [show 13-q=l by omega] at E
  · have B:q+l≤12:=by omega
    unfold normalizeCandidate
    change insert 13 MellinOddKKTwist27SourceGrid.next3 MellinOddKKTwist29SourceGrid.row3 q l*
      MellinOddKKChargeReadout.head₀ 3 q (2*l)/
      MellinOddKKCollinearDirectIncoming.weight (MellinOddKKChargeReadout.a₀ 3) (2*l)=
        insert 13 MellinOddKKTwist27NormalizedP3Grid.grid row q l
    simp only [MellinOddKKTwentyOneSourceGrid.insert,ite_eq_right H]
    exact MellinOddKKTwist27NormalizedP3GridBridge.conversion q l B

theorem absolute (q l:ℕ) (h:q+l≤13)
    (H:trial grid 3 q l=grid q l):
    MellinOddKKClosedTrialRows.trial next3 3 q l=next3 q l:=by
  apply MellinOddKKNormalizedCandidateBridge.absolute next3 3 q l (by norm_num)
  rw [locality 3 q l (normalizeCandidate next3 3) grid,H,conversion q l h]
  intro i k hi hk
  apply conversion
  omega

#print axioms absolute
end AdS4CFT3.MellinOddKKTwist29NormalizedP3Grid
