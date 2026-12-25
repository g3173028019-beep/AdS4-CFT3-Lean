import AdS4CFT3.MellinOddKKSeventhOuterPoint47
import AdS4CFT3.MellinOddKKSeventhInnerPoint47
import AdS4CFT3.MellinOddKKSeventhSpinCharge47
/-!
# Finite seventh-shell interior at external charge 47

Five new equalities read the original four-ordered-leg source with
all existing ancestors subtracted. The three high-spin cells have their
own independently earlier tests. The scalar is a measured OPE primary
at this charge; two finite slices do not determine a charge asymptote.
-/
namespace AdS4CFT3.MellinOddKKSeventhInwardCharge47
open MellinOddKKSixthTriangle (table)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKSeventhLocalCompletion (patch Test)
set_option maxHeartbeats 240000000
set_option maxRecDepth 250000

abbrev row:=MellinOddKKSeventhInwardData.row47

theorem complete (below:∀i j,i+j≤6→spectrum 47 i j=table 47 i j) (q l:ℕ) (d:q+l≤7):
    spectrum 47 q l=patch 47 row q l :=by
  apply MellinOddKKSeventhLocalCompletion.close (p:=47) _ _ (MellinOddKKSeventhLocalCompletion.five
    MellinOddKKSeventhOuterPoint47.q3 MellinOddKKSeventhOuterPoint47.q4 MellinOddKKSeventhOuterPoint47.q5
    MellinOddKKSeventhInnerPoint47.q6 MellinOddKKSeventhInnerPoint47.q7) q l d
  · norm_num only [Nat.cast_ofNat];exact below
  · intro i j a b
    norm_num only [Nat.cast_ofNat]
    exact MellinOddKKSeventhSpinCharge47.restored below a b

theorem scalar_weight (below:∀i j,i+j≤6→spectrum 47 i j=table 47 i j):
    spectrum 47 7 0=3742284603609337996/24596017875 :=by
  rw [complete below 7 0 (by decide)]
  decide +kernel
#print axioms complete
end AdS4CFT3.MellinOddKKSeventhInwardCharge47
