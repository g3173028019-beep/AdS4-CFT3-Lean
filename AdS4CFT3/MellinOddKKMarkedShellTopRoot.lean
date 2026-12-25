import AdS4CFT3.MellinOddKKCollinearTopRoot
/-!
# Exact highest collinear coefficient from the marked shell's root

At the auxiliary top-isolating polynomial node, the second rising
factor of each marked term is (1−k)_k. It vanishes for every k>0.
The highest physical coefficient therefore uses only the outer
depth-limited mark sum and one rising/falling product per mark.
No lower-spin pivot and no inner marked angular sum is required.
-/
namespace AdS4CFT3.MellinOddKKMarkedShellTopRoot
open Finset Polynomial
open MellinOddKKCompositionQuadrature (poch poch_neg_nat)
open MellinOddKKMarkedCollinearPolynomial (mark)
open MellinOddKKDescendantTaylorPolynomial (marked eval_fin)
open MellinOddKKBandLimitedDescendant (coeff)
open MellinOddKKDirichletNodeFunctional (B)
open MellinOddKKCollinearTopRoot (point rising_eval)
open MellinOddKKCollinearRationalBasis (wave coefficient)
open MellinOddKKClosedCollinearProjection (project one linear finite_sum)
open MellinOddKKPhysicalCollinearKernel (kernel)
open MellinOddKKPhysicalWardSpinBand (projected)
open MellinOddKKMarkedShellSpinBand (weight expansion)
noncomputable section

def node (A:ℚ) (s M:ℕ):ℚ:=point (2*(A+s)) (M-s)

theorem mark_dead (A:ℚ) (s M j k:ℕ) (S:s≤M) (K:0<k) (KM:k≤M):
    (mark A s M M j k).eval (node A s M)=0:=by
  unfold mark
  simp only [eval_mul,eval_C,rising_eval]
  have E:2*A+((M:ℚ)-k)+s+node A s M=-((k-1:ℕ):ℚ):=by
    unfold node point
    rw [Nat.cast_sub S,Nat.cast_sub (by omega:1≤k)]
    push_cast;ring
  rw [show M-(M-k)=k by omega,E,poch_neg_nat (by omega:k-1<k),mul_zero]

theorem mark_live (A:ℚ) (s M j:ℕ):
    (mark A s M M j 0).eval (node A s M)=
      (-1:ℚ)^(M-j)*(descPochhammer ℚ (M-j-s)).eval (node A s M)*
      poch (A+s+node A s M) j:=by
  unfold mark
  simp only [Nat.sub_zero,Nat.sub_self,eval_mul,eval_C,rising_eval,poch,mul_one]

def numerator (A z:ℚ) (M D:ℕ):ℚ:=
  let s:=M-2*D
  (-1:ℚ)^M*∑j∈range (min M (2*D)+1),coeff M D j z*
    (descPochhammer ℚ (M-j-s)).eval (node A s M)*poch (A+s+node A s M) j

theorem numerator_exact (A T z:ℚ) (M D:ℕ):
    let s:=M-2*D
    (marked A T z s M M D).eval (node A s M)=numerator A z M D:=by
  let s:=M-2*D
  change (marked A T z s M M D).eval (node A s M)=
    (-1:ℚ)^M*∑j∈range (min M (2*D)+1),coeff M D j z*
      (descPochhammer ℚ (M-j-s)).eval (node A s M)*poch (A+s+node A s M) j
  unfold marked
  simp only [eval_fin,eval_mul,eval_C]
  rw [mul_sum]
  apply sum_congr rfl;intro j hj
  have JM:j≤M:=by have:=mem_range.mp hj;omega
  rw [sum_eq_single 0]
  · rw [mark_live]
    simp only [Nat.choose_zero_right,Nat.cast_one,Nat.sub_zero,MellinOddKKDirichletNodeFunctional.zero,mul_one]
    have E:(-1:ℚ)^j*(-1)^(M-j)=(-1)^M:=by rw [←pow_add,Nat.add_sub_of_le JM]
    calc
      _=coeff M D j z*((-1:ℚ)^j*(-1)^(M-j))*
        (descPochhammer ℚ (M-j-s)).eval (node A s M)*poch (A+s+node A s M) j:=by ac_rfl
      _=_:=by rw [E];ac_rfl
  · intro k hk ne
    have K:k≤M:=by have:=mem_range.mp hk;omega
    rw [mark_dead A s M j k (by omega) (by omega) K,mul_zero]
  · intro h;exfalso;exact h (mem_range.mpr (by omega))

theorem project_top {A:ℚ} (hA:1/2<A) (T z:ℚ) (M D:ℕ):
    let s:=M-2*D
    project A (fun n=>projected M D n z T A) M=weight A T z M D (M-s):=by
  let s:=M-2*D
  change project A (fun n=>projected M D n z T A) M=weight A T z M D (M-s)
  have E:(fun n=>projected M D n z T A)=fun n=>∑k∈range (M-s+1),
    weight A T z M D k*kernel A (s+k) n:=funext (expansion (by linarith) T z M D)
  rw [E,finite_sum]
  rw [sum_eq_single (M-s)]
  · rw [linear,one hA,ite_eq_left (by omega),mul_one]
  · intro k hk ne;rw [linear,one hA,ite_eq_right (by omega),mul_zero]
  · intro h;exfalso;exact h (mem_range.mpr (by omega))

theorem direct {A:ℚ} (hA:1/2<A) (T z:ℚ) (M D:ℕ):
    let s:=M-2*D
    project A (fun n=>projected M D n z T A) M=
      numerator A z M D/(descPochhammer ℚ (M-s)).eval (node A s M)*
       (poch A M^2/poch (2*A) (2*M)):=by
  let s:=M-2*D;let e:=M-s
  change project A (fun n=>projected M D n z T A) M=
    numerator A z M D/(descPochhammer ℚ e).eval (node A s M)*
      (poch A M^2/poch (2*A) (2*M))
  rw [project_top hA T z M D]
  unfold weight
  have H:=MellinOddKKCollinearTopRoot.top (B:=2*(A+s)) (by linarith [Nat.cast_nonneg (α:=ℚ) s]) e
      (marked A T z s M M D) (MellinOddKKDescendantTaylorPolynomial.degree A T z s M M D (by rfl) (by omega))
  change coefficient (2*(A+s)) e (marked A T z s M M D) e*_ = _
  rw [H]
  change (marked A T z s M M D).eval (node A s M)/(wave (2*(A+s)) e e).eval (node A s M)*_ = _
  rw [numerator_exact,show s+e=M by omega]
  unfold wave
  simp only [eval_mul,Nat.sub_self,rising_eval,poch,mul_one]

#print axioms direct
end
end AdS4CFT3.MellinOddKKMarkedShellTopRoot
