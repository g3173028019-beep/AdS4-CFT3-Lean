import AdS4CFT3.MellinOddKKProjectedRadialRecursion
/-!
# Any physical odd-charge source in the same Ward basis

The physical [0040] descendant kernel is kinematical and does
not depend on the Einstein interaction whose source was used
earlier. Thus any independently supplied physical row with
the standard finite Ward expansion has the same exact angular
inverse, strictly radial ancestor subtraction, and true
all-clipped transfer. This theorem keeps the source and the
expansion explicit (for instance, a higher derivative
interaction must independently supply them), without using
any specific unknown primary values as assumptions.
-/
namespace AdS4CFT3.MellinOddKKAnyPhysicalWardSource
open Finset
open MellinOddKKChargeReadout (a₀ head₀ block₀)
open MellinOddKKRationalPhysicalProjection (transfer actual high)
open MellinOddKKRationalDescendantCollinearExpansion (base)
open MellinOddKKClosedCollinearProjection (project finite_congr finite_sum linear)
open MellinOddKKProjectedRadialRecursion (leading_transfer)
noncomputable section

def Expansion (p:ℕ) (row g:ℕ→ℕ→ℚ):Prop:=
  ∀q l n:ℕ,n≤2*l→ row q n=
      ∑i∈range (q+1),∑j∈range (l+(q-i)+1),g i j*block₀ p i (2*j) (q-i) n

def entry (p:ℕ) (g:ℕ→ℕ→ℚ) (q l i j:ℕ):ℚ:=
    g i j*transfer p i (2*j) (q-i) (2*l)

theorem window (p:ℕ) (hp:1<(p:ℚ)) (row g:ℕ→ℕ→ℚ) (E:Expansion p row g) (q l:ℕ):
    project (a₀ p+q) (row q) (2*l)=
      ∑i∈range (q+1),∑j∈range (l+(q-i)+1),entry p g q l i j:=by
  rw [finite_congr _ _ (fun n=>∑i∈range (q+1),∑j∈range (l+(q-i)+1),
    g i j*block₀ p i (2*j) (q-i) n) _ (E q l),finite_sum]
  apply sum_congr rfl;intro i hi
  rw [finite_sum];apply sum_congr rfl;intro j hj
  have I:i≤q:=by have:=mem_range.mp hi;omega
  have C:base (p:ℚ) i (q-i)=a₀ p+q:=by unfold base;rw [Nat.cast_sub I];ring
  unfold entry
  rw [linear,←C,actual hp]

theorem same_shell (p:ℕ) (hp:1<(p:ℚ)) (g:ℕ→ℕ→ℚ) (q l:ℕ):
    ∑j∈range (l+1),entry p g q l q j=g q l*head₀ p q (2*l):=by
  rw [sum_eq_single l]
  · unfold entry;rw [Nat.sub_self,leading_transfer p q l l hp,ite_eq_left rfl]
  · intro j hj ne;unfold entry;rw [Nat.sub_self,leading_transfer p q l j hp,ite_eq_right ne,mul_zero]
  · intro h;exfalso;apply h;exact mem_range.mpr (by omega)

theorem smaller (p:ℕ) (hp:1<(p:ℚ)) (g:ℕ→ℕ→ℚ) (q l i j:ℕ) (J:j<l):
    entry p g q l i j=0:=by
  unfold entry
  rw [←actual hp,high hp i (2*j) (q-i) (2*l) (by omega),mul_zero]

theorem narrow (p:ℕ) (hp:1<(p:ℚ)) (g:ℕ→ℕ→ℚ) (q l i:ℕ):
    ∑j∈range (l+(q-i)+1),entry p g q l i j=
      ∑k∈range (q-i+1),entry p g q l i (l+k):=by
  rw [show l+(q-i)+1=l+(q-i+1) by omega,sum_range_add,
    sum_eq_zero (fun j hj=>smaller p hp g q l i j (mem_range.mp hj)),zero_add]

theorem projected (p:ℕ) (hp:1<(p:ℚ)) (row g:ℕ→ℕ→ℚ) (E:Expansion p row g) (q l:ℕ):
    project (a₀ p+q) (row q) (2*l)=
      (∑i∈range q,∑k∈range (q-i+1),entry p g q l i (l+k))+
      g q l*head₀ p q (2*l):=by
  rw [window p hp row g E q l,sum_range_succ,Nat.sub_self,add_zero,same_shell p hp g]
  congr 1
  apply sum_congr rfl
  intro i _
  exact narrow p hp g _ _ _

theorem physical (p:ℕ) (hp:1<(p:ℚ)) (row g:ℕ→ℕ→ℚ) (E:Expansion p row g) (q l:ℕ):
    g q l=(project (a₀ p+q) (row q) (2*l)-
      ∑i∈range q,∑k∈range (q-i+1),entry p g q l i (l+k))/head₀ p q (2*l):=by
  apply (eq_div_iff (MellinOddKKFiniteWardWindow.head_pos hp q (2*l)).ne').2
  rw [projected p hp row g E q l]
  ring

#print axioms physical
end
end AdS4CFT3.MellinOddKKAnyPhysicalWardSource
