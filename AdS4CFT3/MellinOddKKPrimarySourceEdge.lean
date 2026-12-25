import AdS4CFT3.MellinOddKKSingleSumPrimaryNode
import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
/-!
# The original τ=21, p=5 and p=3 primary-edge Ward inputs

Only the not previously checked spin-16 and spin-18 angular
subtractions are exposed. The exact reduction to a single sum was
proved for the true Mack polynomial, so no generalized-free ansatz
or analytic fitted function is substituted into the descendant side.
-/
namespace AdS4CFT3.MellinOddKKPrimarySourceEdge
open MellinOddKKHigherRowCertificate (trial)
open MellinOddKKChargeReadout (source₀ head₀)
open MellinOddKKTriangularReplay (addTerms)
open MellinOddKKSingleSumPrimaryNode (block original_block)
noncomputable section

def angular (g:ℕ→ℕ→ℚ) (p q l k n:ℕ):ℚ:=
  addTerms (fun j=>g q (k+j)*block p q (2*(k+j)) (2*l)) n

theorem actual_strip (g:ℕ→ℕ→ℚ) (p q l k n:ℕ):
    MellinOddKKIndividualTraceStrips.strip g p q l q k n=angular g p q l k n:=by
  simp only [MellinOddKKIndividualTraceStrips.strip,MellinOddKKIndividualTraceStrips.product,
    angular,Nat.sub_self,original_block]

def extract (g:ℕ→ℕ→ℚ) (p l:ℕ):ℚ:=
  (source₀ p 0 (2*l)-angular g p 0 l 0 l)/head₀ p 0 (2*l)

theorem actual (g:ℕ→ℕ→ℚ) (p l:ℕ):trial g p 0 l=extract g p l:=by
  simp only [trial,extract,angular,addTerms,sub_zero,Nat.zero_add,original_block]

end
end AdS4CFT3.MellinOddKKPrimarySourceEdge
