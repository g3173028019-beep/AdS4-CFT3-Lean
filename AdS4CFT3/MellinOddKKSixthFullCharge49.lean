import AdS4CFT3.MellinOddKKSeventhNeighbor49
import AdS4CFT3.MellinOddKKSixthJoinedPrefix2
/-!
# Full 28-cell sixth primary triangle at p=49, with all ancestors restored

The adjacent new charge in the physical tower after the old p=47 anchor.
It is reached from the same point receipts already scheduled for the
variable-charge certificates. No sixth-shell value at p=49 is assumed.
Only the CP45 parent sources sit at the interface. In particular the
host field theory can use a real finite, not presolved, block expansion.
-/
namespace AdS4CFT3.MellinOddKKSixthFullCharge49
open MellinOddKKSixthFiniteSource (Archive Expansion)
open MellinOddKKSixthTriangle (table)
open MellinOddKKChargeReadout (spectrum)
theorem actual (H:Archive 49) (q l:ℕ) (d:q+l≤6):spectrum 49 q l=table 49 q l :=by
  apply MellinOddKKSeventhNeighbor49.completed H.three H.fortySeven _ _ _ _ d
  · intro i j h
    rw [MellinOddKKSixthTriangle.lower 49 i j h];exact H.lower i j h
  · intro i j e r
    exact MellinOddKKSixthJoinedPrefix2.rows (by norm_num) H (by omega) r

theorem scalar (H:Archive 49):spectrum 49 6 0=496427358215400592/19468824375 :=by
  rw [actual H 6 0 (by decide)]
  decide +kernel

theorem expanded (H:Archive 49) {g:ℕ→ℕ→ℝ} (E:Expansion 6 49 g):
    g 6 0=(496427358215400592/19468824375:ℝ) :=by
  rw [MellinOddKKSixthFiniteSource.recover (p:=49) (by norm_num) E 6 0 (by decide) (by decide),scalar H]
  norm_num
#print axioms actual
end AdS4CFT3.MellinOddKKSixthFullCharge49
