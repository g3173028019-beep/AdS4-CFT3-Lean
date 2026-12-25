import AdS4CFT3.MellinOddKKSeventhNeighborContract
import AdS4CFT3.MellinOddKKSixthFiniteSource
/-! # Physical anchors from the stored equation receipts alone
Restore a finite charge slice after a source-only archive, without
evaluating any old spin or charge again. The only data from the upper
diagonal are the certified original Ward equations themselves; the
higher-spin ancestors are subsequently substituted in strict order. -/
namespace AdS4CFT3.MellinOddKKSixthAnchorRecovery
open MellinOddKKSixthTriangle (table)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKCertifiedRowPrefix (meshPoint)
open MellinOddKKSixthFiniteSource (Archive)

theorem restore {idx n:ℕ} (charge:idx+2=n)
    (lower:∀i j,i+j≤5→spectrum n i j=MellinOddKKFifthTriangle.table n i j)
    (receipts:∀q l,q+l=6→meshPoint table q l idx):
    ∀q l,q+l≤6→spectrum n q l=table n q l:=by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih=>
    intro l d
    by_cases E:q+l≤5
    · rw [MellinOddKKSixthTriangle.lower n q l E,lower q l E]
    have eq:q+l=6:=by omega
    apply MellinOddKKSixthAncestorInsertion.transfer eq lower (fun i j e lt=>ih i lt j (by omega))
    exact MellinOddKKSeventhNeighborContract.original charge (receipts q l eq)

theorem small (H:Archive 3):∀q l,q+l≤6→spectrum 3 q l=table 3 q l:=
  restore (idx:=1) (n:=3) (by decide) H.lower H.three
theorem far (H:Archive 47):∀q l,q+l≤6→spectrum 47 q l=table 47 q l:=
  restore (idx:=45) (n:=47) (by decide) H.lower H.fortySeven
#print axioms restore
end AdS4CFT3.MellinOddKKSixthAnchorRecovery
