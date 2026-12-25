import AdS4CFT3.MellinOddKKSixthAncestorInsertion
/-!
# A complete physical sixth row at the next charge on a seventh-shell stencil

Only four already scheduled sixth-shell interpolation receipts are
needed: q=3,4,5,6 at the *same* adjacent charge, together with the
existing q≤2 physical band. This use of a point is logically separate
from interpolation of any of the unfinished all-charge rays.
-/
namespace AdS4CFT3.MellinOddKKSeventhNeighborContract
open MellinOddKKSixthTriangle (table)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKCertifiedRowPrefix (meshPoint interval)
open MellinOddKKTriangularReplay (cell)

theorem original {idx n q l:ℕ} (eq:idx+2=n) (src:meshPoint table q l idx):
    cell n (table n) q l=table n q l :=by
  unfold meshPoint at src
  have shift:(idx:ℚ)+2=n:=by exact_mod_cast eq
  rw [shift,eq,MellinOddKKHigherRowCertificate.trial_exact] at src
  exact src

theorem neighbor {idx n:ℕ} (charge:idx+2=n)
    (below:∀ i j,i+j≤5→spectrum n i j=table n i j)
    (high:∀ i j,i+j=6→i≤2→spectrum n i j=table n i j)
    (third:meshPoint table 3 3 idx) (fourth:meshPoint table 4 2 idx)
    (fifth:meshPoint table 5 1 idx) (sixth:meshPoint table 6 0 idx):
    ∀q l,q+l≤6→spectrum n q l=table n q l :=by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih=>
    intro l d
    by_cases sm:q+l≤5
    · exact below q l sm
    have shell:q+l=6:=by omega
    by_cases upper:q≤2
    · exact high q l shell upper
    apply MellinOddKKSixthAncestorInsertion.insert shell below (fun i j t e=>ih i e j (by omega))
    apply original charge
    have lo:3≤q:=by omega
    have hi:q≤6:=by omega
    interval_cases q
    · obtain rfl:l=3:=by omega
      exact third
    · obtain rfl:l=2:=by omega
      exact fourth
    · obtain rfl:l=1:=by omega
      exact fifth
    · obtain rfl:l=0:=by omega
      exact sixth

theorem small_slot {q l:ℕ} (H:interval table q l 0 4):meshPoint table q l 3 :=
  H ⟨3,by decide⟩
theorem far_slot {q l:ℕ} (H:interval table q l 44 4):meshPoint table q l 47 :=
  H ⟨3,by decide⟩
#print axioms neighbor
end AdS4CFT3.MellinOddKKSeventhNeighborContract
