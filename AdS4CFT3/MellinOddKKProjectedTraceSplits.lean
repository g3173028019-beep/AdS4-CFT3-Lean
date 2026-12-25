import AdS4CFT3.MellinOddKKExecutableProjectedRows
/-!
# Composable bounded proof strips for the closed projected radial recursion

Only the actual remaining spin window l≤j≤l+q−i is partitioned.
Independent exact strip certificates compose into the original
projected Ward trial, whose direct equality to the actual physical
spectrum is already proved. All older angular-node receipts remain
untouched. The split is a proof-engineering operation, not a change
of the physical operator or approximation of its scalar residue.
-/
namespace AdS4CFT3.MellinOddKKProjectedTraceSplits
open MellinOddKKExecutableProjectedRows (projected block trial)
open MellinOddKKTriangularReplay (addTerms)
open MellinOddKKIndividualTraceStrips (partition)
open MellinOddKKChargeReadout (a₀ source₀ head₀)
open MellinOddKKHigherRowCertificate (addTerms_congr)
noncomputable section

def strip (g:ℕ→ℕ→ℚ) (p q l i k n:ℕ):ℚ:=
  addTerms (fun j=>g i (l+k+j)*block p i (2*(l+k+j)) (q-i) (2*l)) n

theorem append (g:ℕ→ℕ→ℚ) (p q l i k a b:ℕ):
    strip g p q l i k (a+b)=strip g p q l i k a+strip g p q l i (k+a) b:=by
  simpa only [strip,Nat.add_assoc] using partition
    (fun j=>g i (l+k+j)*block p i (2*(l+k+j)) (q-i) (2*l)) a b

theorem assemble (g:ℕ→ℕ→ℚ) (p q l:ℕ) (v:ℕ→ℚ)
    (S:∀i,i<q→strip g p q l i 0 (q-i+1)=v i):
    trial g p q l=(projected (a₀ p+q) (source₀ p q) (2*l)-addTerms v q)/head₀ p q (2*l):=by
  have H:=addTerms_congr _ _ q S
  simp only [strip,Nat.add_zero] at H
  unfold trial;rw [H]

#print axioms assemble
end
end AdS4CFT3.MellinOddKKProjectedTraceSplits
