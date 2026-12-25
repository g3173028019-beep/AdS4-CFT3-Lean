import AdS4CFT3.MellinOddKKFiniteWardWindow
import AdS4CFT3.MellinOddKKRationalPhysicalProjection
/-!
# Exact width-limited radial OPE recursion after the closed collinear projector

The physical complete Ward window fixes all Taylor orders. Apply
the explicitly proved inverse to that window. Every same-shell
primary is now diagonal; all radial ancestors of spin smaller than
the measured spin disappear identically. Thus at row (q,l), the
i<q radial subtraction contains only spins 2l,...,2(l+q−i), a fixed
width q−i+1 independent of l. This is the original whole Ward
equation after a genuine basis change, not a higher-spin ansatz.
-/
namespace AdS4CFT3.MellinOddKKProjectedRadialRecursion
open Finset
open MellinOddKKChargeReadout (spectrum a₀ head₀ block₀ source₀)
open MellinOddKKClosedCollinearProjection (project one linear finite_sum finite_congr)
open MellinOddKKFiniteWardWindow (window head_pos leading)
open MellinOddKKRationalPhysicalProjection (transfer actual high)
open MellinOddKKRationalDescendantCollinearExpansion (base)
noncomputable section

def angular (p q l:ℕ):ℚ:=project (a₀ p+q) (source₀ p q) (2*l)

def entry (p q l i j:ℕ):ℚ:=spectrum p i j*transfer p i (2*j) (q-i) (2*l)

theorem project_window (p q l:ℕ) (hp:1<(p:ℚ)):
    angular p q l=∑i∈range (q+1),∑j∈range (l+(q-i)+1),entry p q l i j:=by
  unfold angular
  rw [finite_congr _ _ (window p q l) _ (fun n N=>(MellinOddKKFiniteWardWindow.all p q l n hp N).symm)]
  unfold window
  rw [finite_sum]
  apply sum_congr rfl;intro i hi
  rw [finite_sum];apply sum_congr rfl;intro j hj
  have I:i≤q:=by have:=mem_range.mp hi;omega
  have E:base (p:ℚ) i (q-i)=a₀ p+q:=by
    unfold base;rw [Nat.cast_sub I];ring
  rw [linear,←E,actual hp];rfl

theorem leading_transfer (p q l j:ℕ) (hp:1<(p:ℚ)):
    transfer p q (2*j) 0 (2*l)=if j=l then head₀ p q (2*j) else 0:=by
  have E:base (p:ℚ) q 0=a₀ p+q:=by unfold base;simp
  rw [←actual hp,E]
  have C:block₀ (p:ℚ) q (2*j) 0=fun n=>head₀ p q (2*j)*
      MellinOddKKPhysicalCollinearKernel.kernel (a₀ p+q) (2*j) n:=funext (leading p q (2*j))
  rw [C,linear,one (show 1/2<a₀ (p:ℚ)+q by unfold a₀;linarith [Nat.cast_nonneg (α:=ℚ) q])]
  by_cases H:j=l
  · subst j;simp
  · rw [ite_eq_right (by omega),ite_eq_right H,mul_zero]

theorem same_shell (p q l:ℕ) (hp:1<(p:ℚ)):
    ∑j∈range (l+1),entry p q l q j=spectrum p q l*head₀ p q (2*l):=by
  rw [sum_eq_single l]
  · unfold entry;rw [Nat.sub_self,leading_transfer p q l l hp,ite_eq_left rfl]
  · intro j hj ne;unfold entry;rw [Nat.sub_self,leading_transfer p q l j hp,ite_eq_right ne,mul_zero]
  · intro h;exfalso;apply h;exact mem_range.mpr (by omega)

theorem lower_spin (p q l i j:ℕ) (hp:1<(p:ℚ)) (H:j<l):
    entry p q l i j=0:=by
  unfold entry
  have E:transfer (p:ℚ) i (2*j) (q-i) (2*l)=0:=by
    rw [←actual hp]
    exact high hp i (2*j) (q-i) (2*l) (by omega)
  rw [E,mul_zero]

theorem narrow (p q l i:ℕ) (hp:1<(p:ℚ)):
    ∑j∈range (l+(q-i)+1),entry p q l i j=
      ∑k∈range (q-i+1),entry p q l i (l+k):=by
  rw [show l+(q-i)+1=l+(q-i+1) by omega,sum_range_add]
  rw [sum_eq_zero (fun j hj=>lower_spin p q l i j hp (mem_range.mp hj)),zero_add]

theorem physical (p q l:ℕ) (hp:1<(p:ℚ)):
    spectrum p q l=(angular p q l-
      ∑i∈range q,∑k∈range (q-i+1),entry p q l i (l+k))/head₀ p q (2*l):=by
  have H:=project_window p q l hp
  rw [sum_range_succ,Nat.sub_self,add_zero,same_shell p q l hp] at H
  have Q:head₀ (p:ℚ) q (2*l)≠0:=(head_pos hp q (2*l)).ne'
  apply (eq_div_iff Q).mpr
  have E:(∑i∈range q,∑j∈range (l+(q-i)+1),entry p q l i j)=
      ∑i∈range q,∑k∈range (q-i+1),entry p q l i (l+k):=by
    apply sum_congr rfl;intro i hi;exact narrow p q l i hp
  rw [E] at H
  rw [H];ring

#print axioms physical
end
end AdS4CFT3.MellinOddKKProjectedRadialRecursion
