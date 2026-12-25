import AdS4CFT3.MellinOddKKCertifiedRowPrefix
/-!
# Adding a sparse diagonal above an actual known primary triangle

A source-only archive need not rebuild a lower tower to add one or
more outward cells at a held-out external charge. The forward physical
solver requires only equality of those lower *spectra*, plus the new
local Ward residuals in radial order. Unused lower-spin entries on
the new diagonal do not enter and may be left completely unspecified.
-/
namespace AdS4CFT3.MellinOddKKSparsePhysicalFrontier
open MellinOddKKChargeReadout (spectrum source_read head_read block_read)
open MellinOddKKTriangularReplay (cell addTerms_fin)
open MellinChargeGermCertificate (Entry)

theorem insert {p:ℚ} {D q l:ℕ} {g:ℕ→ℕ→ℚ} (atDegree:q+l=D+1)
    (below:∀i j,i+j≤D→spectrum p i j=g i j)
    (earlier:∀i j,i+j=D+1→i<q→spectrum p i j=g i j)
    (present:cell p g q l=g q l):spectrum p q l=g q l := by
  rw [←present,MellinOddKKChargeReadout.spectrum,cell]
  simp only [source_read,block_read,head_read,Entry.lit_val,addTerms_fin]
  have down (i:Fin q) (j:Fin (l+(q-i.val)+1)):spectrum p i j=g i j :=by
    have h:i.val+j.val≤D+1:=by have:=i.isLt;have:=j.isLt;omega
    rcases lt_or_eq_of_le h with lo|eq
    · exact below i j (by omega)
    · exact earlier i j eq i.isLt
  have same (j:Fin l):spectrum p q j=g q j:=below q j (by have:=j.isLt;omega)
  simp only [down,same]

theorem extend {p:ℚ} {D R:ℕ} {g:ℕ→ℕ→ℚ}
    (below:∀i j,i+j≤D→spectrum p i j=g i j)
    (sources:∀i j,i+j=D+1→i≤R→cell p g i j=g i j) :
    ∀q l,q+l≤D+1→q≤R→spectrum p q l=g q l := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih=>
    intro l h qr
    by_cases small:q+l≤D
    · exact below q l small
    · have diag:q+l=D+1:=by omega
      exact insert diag below (fun i j e earlier=>ih i earlier j (by omega) (by omega)) (sources q l diag qr)
#print axioms extend
end AdS4CFT3.MellinOddKKSparsePhysicalFrontier
