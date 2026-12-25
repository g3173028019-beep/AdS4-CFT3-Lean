import AdS4CFT3.MellinOddKKHigherRowCertificate
/-!
# Advance a physical charge triangle with only new original-source rows

The previous finite source proof can be consumed through its *spectral*
statement rather than recompiling the old node-bank proof closure.
This variant of diagonal extension is charge-generic and keeps the
earlier exact result explicit in the hypotheses. The old table is
never evaluated through a recursive Ward source to validate itself.
-/
namespace AdS4CFT3.MellinOddKKPhysicalDiagonalGraft
open Finset
open MellinOddKKChargeReadout (spectrum source_read block_read head_read)
open MellinOddKKTriangularReplay (cell replay addTerms_fin)
open MellinOddKKHigherRowCertificate (trial trial_exact hereditary)
open MellinChargeGermCertificate (Entry)
noncomputable section

theorem self (p:ℚ) (q l:ℕ):cell p (spectrum p) q l=spectrum p q l:=by
  unfold cell
  simp only [source_read,block_read,head_read,Entry.lit_val,addTerms_fin]
  conv_rhs=>rw [MellinOddKKChargeReadout.spectrum]

/-- Only the newly exposed diagonal needs source checks. All old
values follow from the previously established spectral theorem. -/
theorem advance {p:ℚ} {D:ℕ} {g:ℕ→ℕ→ℚ}
    (earlier:∀q l,q+l<D→spectrum p q l=g q l)
    (edge:∀q l,q+l=D→cell p g q l=g q l):
    ∀q l,q+l≤D→spectrum p q l=g q l:=by
  apply replay p D g
  intro q l h
  by_cases e:q+l=D
  · exact edge _ _ e
  · rw [hereditary (b:=spectrum p) (fun i j ij=>(earlier i j (by omega)).symm),
      self,earlier _ _ (by omega)]

theorem diagonal {p D:ℕ} {g:ℕ→ℕ→ℚ}
    (earlier:∀q l,q+l<D→spectrum p q l=g q l)
    (edge:∀q:Fin (D+1),trial g p q.val (D-q.val)=g q.val (D-q.val)):
    ∀q l,q+l≤D→spectrum p q l=g q l:=by
  apply advance earlier
  intro q l eq
  have H:=edge ⟨q,by omega⟩
  change trial g p q (D-q)=g q (D-q) at H
  rw [show D-q=l by omega,trial_exact] at H
  exact H

#print axioms advance
#print axioms diagonal
end
end AdS4CFT3.MellinOddKKPhysicalDiagonalGraft
