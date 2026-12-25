import AdS4CFT3.MellinOddKKSixthTriangle
import AdS4CFT3.MellinOddKKCertifiedRowPrefix
/-! # Insertion of a single measured primary into an already solved diagonal
For one new sixth-shell cell it is sufficient that all required
ancestors have their actual primary values. There is no need to rebuild
the lower source residuals or to assume the rest of the sixth diagonal.
This is useful after a source-only archive is resumed at an interior row.
-/
namespace AdS4CFT3.MellinOddKKSixthAncestorInsertion
open MellinOddKKChargeReadout (spectrum source_read block_read head_read)
open MellinOddKKTriangularReplay (cell addTerms_fin)
open MellinChargeGermCertificate (Entry)
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (meshPoint)
theorem insert {p:ℚ} {q l:ℕ} (on:q+l=6)
    (lower:∀i j,i+j≤5→spectrum p i j=table p i j)
    (earlier:∀i j,i+j=6→i<q→spectrum p i j=table p i j)
    (present:cell p (table p) q l=table p q l) : spectrum p q l=table p q l := by
  rw [←present,MellinOddKKChargeReadout.spectrum,cell]
  simp only [source_read,block_read,head_read,Entry.lit_val,addTerms_fin]
  have rad (i:Fin q) (j:Fin (l+(q-i.val)+1)) : spectrum p i j=table p i j := by
    have d:i.val+j.val≤6:=by have:=i.isLt;have:=j.isLt;omega
    rcases lt_or_eq_of_le d with a|b
    · exact lower i j (by omega)
    · exact earlier i j b i.isLt
  have ang (j:Fin l) : spectrum p q j=table p q j :=lower q j (by have:=j.isLt;omega)
  simp only [rad,ang]

theorem anchor_from {k p:ℕ} {q l:ℕ} (kp:k+2=p)
    (src:cell (p:ℚ) (table p) q l=table p q l) : meshPoint table q l k := by
  have C:(k:ℚ)+2=(p:ℚ):=by exact_mod_cast kp
  unfold meshPoint
  rw [C,kp,MellinOddKKHigherRowCertificate.trial_exact]
  exact src

theorem transfer {p:ℚ} {q l:ℕ} (on:q+l=6)
    (lower:∀i j,i+j≤5→spectrum p i j=MellinOddKKFifthTriangle.table p i j)
    (earlier:∀i j,i+j=6→i<q→spectrum p i j=table p i j)
    (present:cell p (table p) q l=table p q l) : spectrum p q l=table p q l :=
  insert on (fun i j d=>(lower i j d).trans (MellinOddKKSixthTriangle.lower p i j d).symm) earlier present

#print axioms insert
end AdS4CFT3.MellinOddKKSixthAncestorInsertion
