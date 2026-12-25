import AdS4CFT3.MellinOddKKAnyPhysicalWardSource
import AdS4CFT3.MellinOddKKFiniteAncestorInverse
/-!
# Universal normalized physical Ward inversion for independent sources

At any true odd KK charge, if the given source has the stated
normalized exact projection and the standard actual Ward
expansion, the primary coefficient is determined by a finite
depth-decreasing recursion with the true all-clipped physical
transfer. Arbitrary sources in this same Ward channel may
be linearly superposed before inversion. No new interaction's
bare source or crossing law is assumed to have been derived.
-/
namespace AdS4CFT3.MellinOddKKAnySourceNormalizedInverse
open Finset
open MellinOddKKChargeReadout (a₀ head₀)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKClosedCollinearProjection (project)
open MellinOddKKAnyPhysicalWardSource (Expansion entry)
open MellinOddKKRelativeWeightShiftProducts (spinProduct)
open MellinOddKKAllDepthShortPhysicalTransfer (shortTransfer)
noncomputable section

def coefficient (p:ℕ) (raw:ℕ→ℕ→ℚ) (q l:ℕ):ℚ:=
    raw q l-∑i:Fin q,∑k∈range (q-i.val+1),
        spinProduct (a₀ p) (2*l:ℕ) k*coefficient p raw i.val (l+k)*
          shortTransfer (a₀ p+i.val) (2*(l+k)) (q-i.val) (2*l)
termination_by q
decreasing_by exact i.isLt

theorem actual (p:ℕ) (hp:1<(p:ℚ)) (row g raw:ℕ→ℕ→ℚ) (E:Expansion p row g)
    (S:∀q l:ℕ,project (a₀ p+q) (row q) (2*l)=weight (a₀ p) (2*l)*raw q l) (q l:ℕ):
    g q l*head₀ p q (2*l)=weight (a₀ p) (2*l)*coefficient p raw q l:=by
  induction q using Nat.strong_induction_on generalizing l with
  | ind q IH=>
    have A:0<a₀ p:=by unfold a₀;linarith
    rw [MellinOddKKAnyPhysicalWardSource.physical p hp row g E q l,
      div_mul_cancel₀ _ (MellinOddKKFiniteWardWindow.head_pos hp q (2*l)).ne',
      S q l,coefficient]
    have T:(∑i∈range q,∑k∈range (q-i+1),entry p g q l i (l+k))=
        weight (a₀ p) (2*l)*∑i:Fin q,∑k∈range (q-i.val+1),
          spinProduct (a₀ p) (2*l:ℕ) k*coefficient p raw i.val (l+k)*
            shortTransfer (a₀ p+i.val) (2*(l+k)) (q-i.val) (2*l):=by
      rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>∑k∈range (q-i+1),entry p g q l i (l+k)),mul_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      unfold entry
      rw [MellinOddKKAllDepthShortPhysicalTransfer.actual p i.val (l+k) (q-i.val) l hp (by omega),
        ←mul_assoc,IH i.val i.isLt (l+k),
        show 2*(l+k)=2*l+2*k by omega,MellinOddKKRelativeWeightShiftProducts.spin A]
      ring
    rw [T]
    ring

theorem linear (p:ℕ) (f g:ℕ→ℕ→ℚ) (c e:ℚ) (q l:ℕ):
    coefficient p (fun i j=>c*f i j+e*g i j) q l=
      c*coefficient p f q l+e*coefficient p g q l:=by
  induction q using Nat.strong_induction_on generalizing l with
  | ind q IH=>
    conv_lhs=>rw [coefficient]
    conv_rhs=>
      lhs
      rhs
      rw [coefficient]
    conv_rhs=>
      rhs
      rhs
      rw [coefficient]
    have E:(∑i:Fin q,∑k∈range (q-i.val+1),
        spinProduct (a₀ p) (2*l:ℕ) k*
          coefficient p (fun i j=>c*f i j+e*g i j) i.val (l+k)*
          shortTransfer (a₀ p+i.val) (2*(l+k)) (q-i.val) (2*l))=
      c*(∑i:Fin q,∑k∈range (q-i.val+1),
          spinProduct (a₀ p) (2*l:ℕ) k*coefficient p f i.val (l+k)*
            shortTransfer (a₀ p+i.val) (2*(l+k)) (q-i.val) (2*l))+
      e*(∑i:Fin q,∑k∈range (q-i.val+1),
          spinProduct (a₀ p) (2*l:ℕ) k*coefficient p g i.val (l+k)*
            shortTransfer (a₀ p+i.val) (2*(l+k)) (q-i.val) (2*l)):=by
      rw [mul_sum,mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [mul_sum,mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro k _
      rw [IH i.val i.isLt (l+k)]
      ring
    rw [E]
    ring

#print axioms actual
#print axioms linear
end
end AdS4CFT3.MellinOddKKAnySourceNormalizedInverse
