import AdS4CFT3.MellinOddKKSeventhOuterPoint3
import AdS4CFT3.MellinOddKKSeventhInnerPoint3
import AdS4CFT3.MellinOddKKSeventhSpinCharge3
/-!
# Finite seventh-shell interior at external charge 3

Five new equalities read the original four-ordered-leg source with
all existing ancestors subtracted. The three high-spin cells have their
own independently earlier tests. The scalar is a measured OPE primary
at this charge; two finite slices do not determine a charge asymptote.
-/
namespace AdS4CFT3.MellinOddKKSeventhInwardCharge3
open MellinOddKKSixthTriangle (table)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKSeventhLocalCompletion (patch Test)
set_option maxHeartbeats 240000000
set_option maxRecDepth 250000

abbrev row:=MellinOddKKSeventhInwardData.row3

theorem complete (below:∀i j,i+j≤6→spectrum 3 i j=table 3 i j) (q l:ℕ) (d:q+l≤7):
    spectrum 3 q l=patch 3 row q l :=by
  apply MellinOddKKSeventhLocalCompletion.close (p:=3) _ _ (MellinOddKKSeventhLocalCompletion.five
    MellinOddKKSeventhOuterPoint3.q3 MellinOddKKSeventhOuterPoint3.q4 MellinOddKKSeventhOuterPoint3.q5
    MellinOddKKSeventhInnerPoint3.q6 MellinOddKKSeventhInnerPoint3.q7) q l d
  · norm_num only [Nat.cast_ofNat];exact below
  · intro i j a b
    norm_num only [Nat.cast_ofNat]
    exact MellinOddKKSeventhSpinCharge3.restored below a b

theorem scalar_weight (below:∀i j,i+j≤6→spectrum 3 i j=table 3 i j):
    spectrum 3 7 0=12608026259/356745675 :=by
  rw [complete below 7 0 (by decide)]
  decide +kernel
#print axioms complete
end AdS4CFT3.MellinOddKKSeventhInwardCharge3
