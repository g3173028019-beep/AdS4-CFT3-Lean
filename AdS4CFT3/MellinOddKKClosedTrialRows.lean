import AdS4CFT3.MellinOddKKFastClosedTower
import AdS4CFT3.MellinOddKKProjectedTraceSplits
/-!
# Bounded higher-twist diagonal evaluation from the closed source

The new diagonal consumes only the actually contributing prior
radial ancestors. The original source is evaluated by the q+1-term
closed expression, and all descendant coefficients by the actual
rational even pivot. Every finite certificate is independent of
any one-loop aggregate; no historical Ward node is recomputed.
-/
namespace AdS4CFT3.MellinOddKKClosedTrialRows
open Finset
open MellinOddKKChargeReadout (spectrum a₀ source₀ head₀)
open MellinOddKKFastClosedTower (source source_exact)
open MellinOddKKEvenBandPivot (block block_exact)
open MellinOddKKTriangularReplay (addTerms)
open MellinOddKKRayTriangle (addTerms_range)
open MellinOddKKHigherRowCertificate (addTerms_congr)
open MellinOddKKIndividualTraceStrips (partition)
noncomputable section

def strip (g:ℕ→ℕ→ℚ) (p q l i k n:ℕ):ℚ:=
  addTerms (fun j=>g i (l+k+j)*block p i (l+k+j) (q-i) l) n

def trial (g:ℕ→ℕ→ℚ) (p q l:ℕ):ℚ:=
  (source p q l-addTerms (fun i=>strip g p q l i 0 (q-i+1)) q)/head₀ p q (2*l)

theorem append (g:ℕ→ℕ→ℚ) (p q l i k a b:ℕ):
    strip g p q l i k (a+b)=strip g p q l i k a+strip g p q l i (k+a) b:=by
  simpa only [strip,Nat.add_assoc] using partition
    (fun j=>g i (l+k+j)*block p i (l+k+j) (q-i) l) a b

theorem assemble (g:ℕ→ℕ→ℚ) (p q l:ℕ) (v:ℕ→ℚ)
    (S:∀i,i<q→strip g p q l i 0 (q-i+1)=v i):
    trial g p q l=(source p q l-addTerms v q)/head₀ p q (2*l):=by
  unfold trial
  rw [addTerms_congr _ _ q S]

theorem same (g:ℕ→ℕ→ℚ) (p q l:ℕ) (hp:1<(p:ℚ)):
    trial g p q l=MellinOddKKExecutableProjectedRows.trial g p q l:=by
  rw [←MellinOddKKEvenBandPivot.same g p q l hp]
  unfold trial strip MellinOddKKEvenBandPivot.trial
  simp only [Nat.add_zero]
  congr 2
  rw [source_exact,←MellinOddKKClosedProjectedRecurrence.angular_exact p q l hp]
  unfold MellinOddKKProjectedRadialRecursion.angular
  rw [MellinOddKKExecutableProjectedRows.projected_exact]

theorem advance {p D:ℕ} {g:ℕ→ℕ→ℚ} (hp:1<(p:ℚ))
    (earlier:∀q l,q+l<D→spectrum p q l=g q l)
    (edge:∀q:Fin (D+1),trial g p q.val (D-q.val)=g q.val (D-q.val)):
    ∀q l,q+l≤D→spectrum p q l=g q l:=by
  apply MellinOddKKExecutableProjectedRows.advance hp earlier
  intro q
  rw [←same g p q.val (D-q.val) hp]
  exact edge q

#print axioms same
#print axioms advance
end
end AdS4CFT3.MellinOddKKClosedTrialRows
