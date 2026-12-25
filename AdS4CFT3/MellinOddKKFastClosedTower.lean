import AdS4CFT3.MellinOddKKExecutableClosedTower
import AdS4CFT3.MellinOddKKEvenBandPivot
/-!
# Rational pivot evaluation of the complete closed Ward tower

The well-founded primary recursion may use the original physical
even pivot instead of the abstract polynomial-basis transfer.
This uses only the finite marked-spin rational Taylor trace,
inverting a triangular band of at most d+1 entries. No unknown
spectrum, angular coefficient fit or old charge table is required.
-/
namespace AdS4CFT3.MellinOddKKFastClosedTower
open Finset
open MellinOddKKChargeReadout (a₀ B₀ residue₀ spectrum head₀)
open MellinOddKKClosedSourceProjection (answer)
open MellinOddKKClosedProjectedRecurrence (exactSource)
open MellinOddKKEvenBandPivot (block block_exact)
open MellinOddKKTriangularReplay (addTerms)
open MellinOddKKExecutableClosedTower (computed)
noncomputable section

def source (p q l:ℕ):ℚ:=addTerms (fun k=>residue₀ p q k*
    answer (a₀ p+q) (B₀ p+2*q-k) (2*l)) (q+1)

theorem source_exact (p q l:ℕ):source p q l=exactSource p q l:=by
  unfold source exactSource
  rw [MellinOddKKTriangularReplay.addTerms_fin]
  exact Fin.sum_univ_eq_sum_range (fun k:ℕ=>residue₀ p q k*answer (a₀ p+q) (B₀ p+2*q-k) (2*l)) _

def evaluate (p q l:ℕ):ℚ:=
  (source p q l-∑i:Fin q,∑k∈range (q-i.val+1),evaluate p i.val (l+k)*
    block p i.val (l+k) (q-i.val) l)/head₀ p q (2*l)
termination_by q
decreasing_by exact i.isLt

theorem equal (p:ℕ) (hp:1<(p:ℚ)) (q l:ℕ):evaluate p q l=computed p q l:=by
  induction q using Nat.strong_induction_on generalizing l with
  | ind q ih=>
    rw [evaluate,computed,source_exact]
    congr 2
    apply sum_congr rfl;intro i hi
    apply sum_congr rfl;intro k hk
    rw [ih i.val i.isLt (l+k),block_exact _ _ _ _ _ hp]

theorem actual (p:ℕ) (hp:1<(p:ℚ)) (q l:ℕ):evaluate p q l=spectrum p q l:=
  (equal p hp q l).trans (MellinOddKKExecutableClosedTower.actual p hp q l)

#print axioms actual
end
end AdS4CFT3.MellinOddKKFastClosedTower
