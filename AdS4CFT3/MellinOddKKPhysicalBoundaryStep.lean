import AdS4CFT3.MellinOddKKHigherRowCertificate
/-!
# Extend an inherited finite physical spectrum on an entirely fresh diagonal

The former boundary is known as an actual spectrum, not as a replay
table requiring redundant raw checks. The new source equations are
the only tests required by the recursion. A lighter dependency than
the symbolic all-charge interpolation machinery suffices.
-/
namespace AdS4CFT3.MellinOddKKPhysicalBoundaryStep
open MellinOddKKHigherRowCertificate (trial trial_exact advance)
open MellinOddKKTriangularReplay (cell addTerms_fin)
open MellinOddKKChargeReadout (spectrum source_read block_read head_read)
open MellinChargeGermCertificate (Entry)
theorem self (p:ℚ) (q l:ℕ):cell p (spectrum p) q l=spectrum p q l:=by
  conv_rhs=>rw [MellinOddKKChargeReadout.spectrum]
  simp only [cell,source_read,block_read,head_read,Entry.lit_val,addTerms_fin]

theorem extend (p d:ℕ) (g:ℕ→ℕ→ℚ)
    (prior:∀i j,i+j≤d→spectrum p i j=g i j)
    (fresh:∀q:Fin (d+2),trial g p q.val (d+1-q.val)=g q.val (d+1-q.val)) :
    ∀i j,i+j≤d+1→spectrum p i j=g i j:=by
  apply advance p d (spectrum p) g (fun q l _=>self p q l)
  · exact fun q l h=>(prior q l h).symm
  · intro q l H
    have E:=fresh ⟨q,by omega⟩
    change trial g p q (d+1-q)=g q (d+1-q) at E
    rw [show d+1-q=l by omega,trial_exact] at E
    exact E

#print axioms extend
end AdS4CFT3.MellinOddKKPhysicalBoundaryStep
