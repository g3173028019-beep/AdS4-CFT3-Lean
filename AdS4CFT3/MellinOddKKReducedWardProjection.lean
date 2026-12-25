import AdS4CFT3.MellinOddKKDescendantReducedNode
import AdS4CFT3.MellinOddKKIndividualTraceStrips
/-!
# Use the all-spin angular contraction inside the actual tree Ward source

The external Barnes source and primary normalization are untouched.
Splitting an ancestor row works with the same contiguous strip
identity as the integer proof, so a high-spin member need not force
the re-evaluation of certified lower rows.
-/
namespace AdS4CFT3.MellinOddKKReducedWardProjection
open MellinOddKKDescendantReducedNode (block original_block)
open MellinOddKKIntegerReplay (radial)
open MellinOddKKChargeReadout (source₀ head₀)
open MellinOddKKTriangularReplay (addTerms)
noncomputable section

def product (g:ℕ→ℕ→ℚ) (p q l i j:ℕ):ℚ:=
  g i j*block p i (2*j) (q-i) (2*l)

def strip (g:ℕ→ℕ→ℚ) (p q l i k n:ℕ):ℚ:=
  addTerms (fun j=>product g p q l i (k+j)) n

theorem original_strip (g:ℕ→ℕ→ℚ) (p q l i k n:ℕ):
    MellinOddKKIndividualTraceStrips.strip g p q l i k n=strip g p q l i k n:=by
  simp only [MellinOddKKIndividualTraceStrips.strip,MellinOddKKIndividualTraceStrips.product,
    strip,product,original_block]

def read (g:ℕ→ℕ→ℚ) (p q l:ℕ):ℚ:=
  (source₀ p q (2*l)-addTerms (fun i=>strip g p q l i 0 (l+(q-i)+1)) q-
    strip g p q l q 0 l)/head₀ p q (2*l)

theorem actual (g:ℕ→ℕ→ℚ) (p q l:ℕ):MellinOddKKHigherRowCertificate.trial g p q l=read g p q l:=by
  simp only [MellinOddKKHigherRowCertificate.trial,read,strip,product,original_block,
    Nat.zero_add,Nat.sub_self]
end
end AdS4CFT3.MellinOddKKReducedWardProjection
