import AdS4CFT3.MellinOddKKSixthR3Charges0
import AdS4CFT3.MellinOddKKSixthR4Charges0
import AdS4CFT3.MellinOddKKSixthR5Charges0
import AdS4CFT3.MellinOddKKSixthR6Charges0
import AdS4CFT3.MellinOddKKSeventhNeighborContract
/-!
# Actual adjacent sixth-shell readout at external charge 5
This uses existing interpolation receipts, not separate evaluations
of the sixth-shell Ward equation. All printed scalar fractions are in
the original primarily subtracted normalization before the fixed-shell
vertex multiplies them.
-/
namespace AdS4CFT3.MellinOddKKSeventhNeighbor5
open MellinOddKKCertifiedRowPrefix (meshPoint)
open MellinOddKKSeventhNeighborContract (neighbor small_slot far_slot)
open MellinOddKKSixthTriangle (table)
open MellinOddKKChargeReadout (spectrum)
theorem completed (ref:∀q l,q+l=6→meshPoint table q l 1)
    (far:∀q l,q+l=6→meshPoint table q l 45)
    (older:∀i j,i+j≤5→spectrum 5 i j=table 5 i j)
    (outward:∀i j,i+j=6→i≤2→spectrum 5 i j=table 5 i j)
    (q l:ℕ) (d:q+l≤6) : spectrum 5 q l=table 5 q l :=by
  apply neighbor (idx:=3) (n:=5) (by decide) _ _
    (small_slot (MellinOddKKSixthR3Charges0.checked (ref 3 3 (by decide)) (far 3 3 (by decide))))
    (small_slot (MellinOddKKSixthR4Charges0.checked (ref 4 2 (by decide)) (far 4 2 (by decide))))
    (small_slot (MellinOddKKSixthR5Charges0.checked (ref 5 1 (by decide)) (far 5 1 (by decide))))
    (small_slot (MellinOddKKSixthR6Charges0.checked (ref 6 0 (by decide)) (far 6 0 (by decide))))
    q l d
  · norm_num only [Nat.cast_ofNat];exact older
  · norm_num only [Nat.cast_ofNat];exact outward
theorem scalar_weight (ref:∀q l,q+l=6→meshPoint table q l 1)
    (far:∀q l,q+l=6→meshPoint table q l 45)
    (older:∀i j,i+j≤5→spectrum 5 i j=table 5 i j)
    (outward:∀i j,i+j=6→i≤2→spectrum 5 i j=table 5 i j):
    spectrum 5 6 0=24712361347/118915225 :=by
  rw [completed ref far older outward 6 0 (by decide)]
  decide +kernel
#print axioms completed
end AdS4CFT3.MellinOddKKSeventhNeighbor5
