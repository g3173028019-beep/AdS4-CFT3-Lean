import AdS4CFT3.MellinOddKKSixthWardShell
import Mathlib.LinearAlgebra.Matrix.Block
/-! # Nonsingular 7×7 primary-to-residue map on the true sixth Ward shell
The matrix below is built out of the actual four-leg Mack blocks and
the two crossed Ward normalizations, not from the candidate values
of the seven diagonal primaries. Every power of 4 in its diagonal
is the same because 2q+J=12 on this shell.
-/
namespace AdS4CFT3.MellinOddKKSixthWardOperator
open Finset Matrix
open MellinOddKKChargeReadout (spectrum head₀ ward₀)
open MellinOddKKSixthWardShell (coupling head response drive old)
open MellinOddKKCompositionQuadrature (poch)
noncomputable section

def entry (p:ℚ) (q i:ℕ):ℝ:=
  if i<q then coupling p q i else if i=q then head p q else 0
def operator (p:ℚ): Matrix (Fin 7) (Fin 7) ℝ:=fun q i=>entry p q.val i.val

theorem apply_at (p:ℚ) (x:ℕ→ℝ) (q:Fin 7):
    ((operator p).mulVec (fun i=>x i.val)) q=response p x q.val :=by
  change (∑i:Fin 7,entry p q.val i.val*x i.val)=_
  rw [Fin.sum_univ_eq_sum_range (fun i=>entry p q.val i*x i)]
  have eq: (∑i ∈ range (q.val+1),entry p q.val i*x i)=∑i ∈ range 7,entry p q.val i*x i:=by
    apply sum_subset (range_mono q.isLt)
    intro i _ outside
    have h : q.val < i :=by simp only [mem_range] at outside;omega
    simp [entry,not_lt.mpr h.le,ne_of_gt h]
  rw [←eq,sum_range_succ,response,Fin.sum_univ_eq_sum_range (fun i=>x i*coupling p q.val i)]
  have L:(∑i ∈ range q.val,entry p q.val i*x i)=∑i ∈ range q.val,x i*coupling p q.val i:=by
    apply sum_congr rfl;intro i hi;simp [entry,mem_range.mp hi,mul_comm]
  rw [L];simp [entry,mul_comm]

theorem triangular (p:ℚ):(operator p).IsLowerTriangular :=by
  intro i j hij
  have h:i.val<j.val:=hij
  simp [operator,entry,not_lt.mpr h.le,ne_of_gt h]

theorem determinant (p:ℚ):(operator p).det=∏q:Fin 7,head p q.val:=by
  rw [Matrix.det_of_isLowerTriangular _ (triangular p)]
  simp [operator,entry]

theorem invertible_on_ray {p:ℚ} (hp:1<p):IsUnit (operator p) :=by
  apply (Matrix.isUnit_iff_isUnit_det _).2
  apply isUnit_iff_ne_zero.mpr
  rw [determinant]
  exact Finset.prod_ne_zero_iff.mpr fun q _=>MellinOddKKSixthWardShell.nonzero hp q

def flatHead (q:ℕ):ℚ:=poch (1/2) (2*(6-q))/((4:ℚ)^12*(2*(6-q)).factorial)
def wardRatio (p:ℚ) (q:ℕ):ℚ:=ward₀ (p+2*q) (2*(6-q))/ward₀ p 0
theorem diagonal_normalization (p:ℚ) {q:ℕ} (hq:q≤6):
    head p q=((flatHead q*wardRatio p q:ℚ):ℝ) :=by
  have E:head₀ p q (2*(6-q))=flatHead q*wardRatio p q:=by
    unfold head₀ flatHead wardRatio
    rw [show 2*q+2*(6-q)=12 by omega]
    simp only [div_eq_mul_inv,_root_.mul_inv_rev];ring
  unfold head;exact_mod_cast E

theorem physical {p:ℚ} (hp:1<p)
    (lower:∀i j,i+j≤5→spectrum p i j=MellinOddKKFifthTriangle.table p i j):
    (operator p).mulVec (fun i=>(spectrum p i (6-i.val):ℝ))=fun q=>drive p (old p) q.val :=by
  funext q
  rw [apply_at (x:=fun i=>(spectrum p i (6-i):ℝ))]
  exact (MellinOddKKSixthWardShell.with_fifth (MellinOddKKSixthFiniteSource.built hp 6)
    (fun a b d=>by unfold old;rw [lower a b d]) (by have:=q.isLt;omega)).symm

#print axioms physical
end
end AdS4CFT3.MellinOddKKSixthWardOperator
