import AdS4CFT3.MellinWardFiniteHeightTransfer
import AdS4CFT3.MellinOddKKChargeReadout
/-!
# Noniterative finite-path expression for the original odd-charge OPE

The physical off-diagonal weights are the actual Mack/Barnes
descendant projection, divided by the actual current Ward head.
Neither a candidate coefficient table nor the flat approximation
enters the formula. CP51 proved the independent all-p descendant
cutoff that justifies this exact triangular source support.
-/
namespace AdS4CFT3.MellinOddKKFiniteHeightPhysicalInverse
open Finset
open MellinWardFiniteHeightTransfer (Row Weight height transfer solution path directed)
open MellinOddKKChargeReadout (source₀ head₀ block₀ spectrum)
noncomputable section

def W (p:ℚ):Weight:=fun q l i j=>
  -block₀ p i (2*j) (q-i) (2*l)/head₀ p q (2*l)

def B (p:ℚ):Row:=fun q l=>source₀ p q (2*l)/head₀ p q (2*l)

theorem range2 {q l:ℕ} (f:ℕ→ℕ→ℚ):
    (∑i:Fin q,∑j:Fin (l+(q-i.val)+1),f i j)=
    ∑i∈range q,∑j∈range (l+(q-i)+1),f i j:=by
  rw [←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl;intro i _
  exact Fin.sum_univ_eq_sum_range (f i) _

theorem fixed (p:ℚ) (q l:ℕ):
    spectrum p q l=B p q l+transfer (W p) (spectrum p) q l:=by
  let h:=head₀ p q (2*l)
  let f:=fun i j=>spectrum p i j*block₀ p i (2*j) (q-i) (2*l)
  let g:=fun j=>spectrum p q j*block₀ p q (2*j) 0 (2*l)
  conv_lhs=>rw [MellinOddKKChargeReadout.spectrum]
  change (source₀ p q (2*l)-(∑i:Fin q,∑j:Fin (l+(q-i.val)+1),f i j)-(∑j:Fin l,g j))/h=_
  rw [range2 f,Fin.sum_univ_eq_sum_range g]
  have F (i j:ℕ):W p q l i j*spectrum p i j=(-h⁻¹)*f i j:=by unfold W f h;ring
  have G (j:ℕ):W p q l q j*spectrum p q j=(-h⁻¹)*g j:=by
    unfold W g h;rw [Nat.sub_self];ring
  unfold transfer
  simp only [F,←mul_sum]
  have fg:f q=g:=by funext j;unfold f g;rw [Nat.sub_self]
  rw [fg];unfold B h
  ring

theorem actual (p:ℚ):spectrum p=solution (W p) (B p):=
  MellinWardFiniteHeightTransfer.unique (W p) (B p) (spectrum p) (fixed p)

theorem finite_paths (p:ℚ) (q l:ℕ):
    spectrum p q l=∑m∈range (height q l+1),path (W p) (B p) m q l:=by
  rw [actual];exact MellinWardFiniteHeightTransfer.expansion _ _ _ _ _

/-- The entire diagonal and its lower ancestry agree with a single
finite iteration count, 2D+1, independent of the largest Mellin-spin
polynomial degree appearing before the angular integration. -/
theorem diagonal (p:ℚ) {D q l:ℕ} (h:q+l≤D):
    spectrum p q l=directed (W p) (B p) (2*D+1) q l:=by
  rw [actual];exact MellinWardFiniteHeightTransfer.finite_diagonal _ _ h

#print axioms actual
#print axioms finite_paths
end
end AdS4CFT3.MellinOddKKFiniteHeightPhysicalInverse
