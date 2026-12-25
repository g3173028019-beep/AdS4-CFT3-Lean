import AdS4CFT3.MellinOddKKSixthR3Charges44
import AdS4CFT3.MellinOddKKSixthR4Charges44
import AdS4CFT3.MellinOddKKSixthR5Charges44
import AdS4CFT3.MellinOddKKSixthR6Charges44
import AdS4CFT3.MellinOddKKSeventhNeighborContract
/-!
# Actual adjacent sixth-shell readout at external charge 49
This uses existing interpolation receipts, not separate evaluations
of the sixth-shell Ward equation. All printed scalar fractions are in
the original primarily subtracted normalization before the fixed-shell
vertex multiplies them.
-/
namespace AdS4CFT3.MellinOddKKSeventhNeighbor49
open MellinOddKKCertifiedRowPrefix (meshPoint)
open MellinOddKKSeventhNeighborContract (neighbor small_slot far_slot)
open MellinOddKKSixthTriangle (table)
open MellinOddKKChargeReadout (spectrum)
theorem completed (ref:∀q l,q+l=6→meshPoint table q l 1)
    (far:∀q l,q+l=6→meshPoint table q l 45)
    (older:∀i j,i+j≤5→spectrum 49 i j=table 49 i j)
    (outward:∀i j,i+j=6→i≤2→spectrum 49 i j=table 49 i j)
    (q l:ℕ) (d:q+l≤6) : spectrum 49 q l=table 49 q l :=by
  apply neighbor (idx:=47) (n:=49) (by decide) _ _
    (far_slot (MellinOddKKSixthR3Charges44.checked (ref 3 3 (by decide)) (far 3 3 (by decide))))
    (far_slot (MellinOddKKSixthR4Charges44.checked (ref 4 2 (by decide)) (far 4 2 (by decide))))
    (far_slot (MellinOddKKSixthR5Charges44.checked (ref 5 1 (by decide)) (far 5 1 (by decide))))
    (far_slot (MellinOddKKSixthR6Charges44.checked (ref 6 0 (by decide)) (far 6 0 (by decide))))
    q l d
  · norm_num only [Nat.cast_ofNat];exact older
  · norm_num only [Nat.cast_ofNat];exact outward
theorem scalar_weight (ref:∀q l,q+l=6→meshPoint table q l 1)
    (far:∀q l,q+l=6→meshPoint table q l 45)
    (older:∀i j,i+j≤5→spectrum 49 i j=table 49 i j)
    (outward:∀i j,i+j=6→i≤2→spectrum 49 i j=table 49 i j):
    spectrum 49 6 0=496427358215400592/19468824375 :=by
  rw [completed ref far older outward 6 0 (by decide)]
  decide +kernel
#print axioms completed
end AdS4CFT3.MellinOddKKSeventhNeighbor49
