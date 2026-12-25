import AdS4CFT3.MellinOddKKClosedProjectedRecurrence
/-!
# A terminating all-order evaluated odd KK primary tower

The previous closed Ward theorem yields a genuine well-founded
recursive evaluation, with no reference to the unknown physical
spectrum on its right-hand side. Every recursive call strictly
reduces radial depth; arbitrary target spins can be supplied.
The kernel equality to the original Ward spectrum follows by
radial induction, not by a finite benchmark or interpolation.
-/
namespace AdS4CFT3.MellinOddKKExecutableClosedTower
open Finset
open MellinOddKKChargeReadout (spectrum head₀)
open MellinOddKKClosedProjectedRecurrence (exactSource)
open MellinOddKKRationalPhysicalProjection (transfer)
noncomputable section

def computed (p q l:ℕ):ℚ:=
    (exactSource p q l-
      ∑i:Fin q,∑k∈range (q-i.val+1),computed p i.val (l+k)*
        transfer p i.val (2*(l+k)) (q-i.val) (2*l))/head₀ p q (2*l)
termination_by q
decreasing_by exact i.isLt

theorem actual (p:ℕ) (hp:1<(p:ℚ)) (q l:ℕ):computed p q l=spectrum p q l:=by
  induction q using Nat.strong_induction_on generalizing l with
  | ind q ih=>
    rw [computed,MellinOddKKClosedProjectedRecurrence.physical p q l hp]
    congr 2
    rw [←Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl;intro i hi
    apply sum_congr rfl;intro k hk
    rw [ih i.val i.isLt (l+k)]
    rfl

/-- The resulting explicit evaluation also satisfies the full
unprojected Ward system because it equals the true spectrum;
all angular ancestor coefficients are the original block, not
an assumed collinear approximation. -/
theorem full_window (p q l n:ℕ) (hp:1<(p:ℚ)) (N:n≤2*l):
    MellinOddKKChargeReadout.source₀ p q n=
      ∑i∈range (q+1),∑j∈range (l+(q-i)+1),computed p i j*
        MellinOddKKChargeReadout.block₀ p i (2*j) (q-i) n:=by
  rw [←MellinOddKKFiniteWardWindow.all p q l n hp N]
  unfold MellinOddKKFiniteWardWindow.window
  simp_rw [actual p hp]

#print axioms actual
end
end AdS4CFT3.MellinOddKKExecutableClosedTower
