import AdS4CFT3.MellinProjection
import Mathlib.RingTheory.Polynomial.ShiftedLegendre
/-! # Exact Mellin moments of the shifted Legendre projector
The stress-tensor lightcone projector becomes a shifted Legendre polynomial after
the rising-factorial transform. We sum its Barnes moments at arbitrary spin by an
exact contiguous relation, not by fitting the first seven spins. -/
namespace AdS4CFT3.MellinLegendre
open Polynomial Finset MellinProjection
noncomputable section
def A (h n:ℕ):ℚ:=(-1)^n*(h.choose n:ℚ)*((h+n).choose h:ℚ)
def leg (h:ℕ):ℚ[X]:=(shiftedLegendre h).map (Int.castRingHom ℚ)
theorem leg_exp (h:ℕ):leg h=∑ n∈range (h+1),C (A h n)*X^n:=by
  simp [leg,shiftedLegendre,A,Polynomial.map_sum]
theorem leg_sym (h:ℕ):leg h=(-1)^h*(leg h).comp (1-X):=by
  have E:=congrArg (Polynomial.map (Int.castRingHom ℚ)) (neg_one_pow_mul_shiftedLegendre_comp_one_sub_X_eq h).symm
  simpa only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_neg,Polynomial.map_one,map_comp,
    Polynomial.map_sub,map_X,leg] using E
def L (c:ℚ):ℚ[X] →ₗ[ℚ] ℚ:=Polynomial.lsum (fun n:ℕ=>((n:ℚ)+c)⁻¹ • LinearMap.id)
@[simp] theorem L_cx (c a:ℚ)(n:ℕ):L c (C a*X^n)=a/((n:ℚ)+c):=by
  rw [C_mul_X_pow_eq_monomial];simp [L,Polynomial.lsum_apply,Polynomial.sum_monomial_index,div_eq_inv_mul]
@[simp] theorem L_C_mul (c a:ℚ)(p:ℚ[X]):L c (C a*p)=a*L c p:=by
  rw [←smul_eq_C_mul,map_smul];rfl
def S (c:ℚ)(h:ℕ):ℚ:=L c (leg h)
theorem S_exp (c:ℚ)(h:ℕ):S c h=∑ n∈range (h+1),A h n/((n:ℚ)+c):=by simp only [S,leg_exp,map_sum,L_cx]
theorem sumA (h:ℕ):∑ n∈range (h+1),A h n=(-1)^h:=by
  have H:=shiftedLegendre_eval_symm h (1:ℚ)
  simpa [shiftedLegendre,A,zero_pow_eq] using H
theorem A_rec (h n:ℕ)(hn:n≤h+1):
    ((h:ℚ)+1-n)*A (h+1) n=((h:ℚ)+1+n)*A h n:=by
  have r:=(Nat.choose_mul_succ_eq h n)
  have r' : (h.choose n:ℚ)*((h:ℚ)+1)=((h+1).choose n:ℚ)*((h:ℚ)+1-n):=by
    exact_mod_cast r
  have p : ((h+n).choose h:ℚ)*((h:ℚ)+(n:ℚ)+1)=((h+1+n).choose (h+1):ℚ)*((h:ℚ)+1):=by
    have v:=Nat.add_one_mul_choose_eq (h+n) h
    rw [Nat.mul_comm (h+n+1),show h+n+1=h+1+n by omega] at v
    have v': ((h+n).choose h:ℚ)*((h:ℚ)+1+n)=((h+1+n).choose (h+1):ℚ)*((h:ℚ)+1):=by exact_mod_cast v
    linear_combination v'
  unfold A
  linear_combination ((-1:ℚ)^n*((h+1+n).choose (h+1):ℚ))*(-r')+
    ((-1:ℚ)^n*(h.choose n:ℚ))*(-p)
theorem recur {c:ℚ}(hc:0<c)(h:ℕ):
    (c+h+1)*S c (h+1)=((h:ℚ)+1-c)*S c h:=by
  let g (k n:ℕ):=A k n/((n:ℚ)+c)
  have pad:∑ n∈range (h+2),g h n=∑ n∈range (h+1),g h n:=by
    rw [sum_range_succ];simp [g,A]
  have padA:∑ n∈range (h+2),A h n=∑ n∈range (h+1),A h n:=by
    rw [sum_range_succ];simp [A]
  have step (n:ℕ)(hn:n∈range (h+2)):
      (c+h+1)*g (h+1) n-((h:ℚ)+1-c)*g h n=A (h+1) n+A h n:=by
    have H:=A_rec h n (by simp only [mem_range] at hn;omega)
    have e:(n:ℚ)+c≠0:=by positivity
    dsimp [g];field_simp [e];linear_combination H
  rw [←sub_eq_zero,S_exp,S_exp]
  change (c+h+1)*(∑ n∈range (h+2),g (h+1) n)-((h:ℚ)+1-c)*(∑ n∈range (h+1),g h n)=0
  rw [←pad,mul_sum,mul_sum,←sum_sub_distrib,sum_congr rfl step,sum_add_distrib,padA,sumA,sumA,pow_succ];ring
theorem half (h:ℕ):S (1/2) h=2/(2*(h:ℚ)+1):=by
  induction h with
  | zero=>norm_num [S_exp,A]
  | succ h ih=>
    have r:=recur (by norm_num:0<(1/2:ℚ)) h
    rw [ih] at r;push_cast
    field_simp [show 2*(h:ℚ)+1≠0 by positivity] at r
    apply (eq_div_iff (by positivity)).2
    nlinarith
theorem ones (h:ℕ):S 1 (h+1)=0 ∧ S 2 (h+2)=0:=by
  induction h with
  | zero=>norm_num [S_exp,A,Nat.choose,Finset.sum_range_succ]
  | succ h ih=>
    constructor
    · have r:=recur (by norm_num:0<(1:ℚ)) (h+1);rw [ih.1,mul_zero] at r;exact (mul_eq_zero.mp r).resolve_left (by positivity)
    · have r:=recur (by norm_num:0<(2:ℚ)) (h+2);rw [ih.2,mul_zero] at r;exact (mul_eq_zero.mp r).resolve_left (by positivity)
#print axioms half
end
end AdS4CFT3.MellinLegendre
