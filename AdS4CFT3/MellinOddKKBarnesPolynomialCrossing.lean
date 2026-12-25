import AdS4CFT3.MellinOddKKBarnesNewtonCoordinates
import Mathlib.RingTheory.Polynomial.Pochhammer
/-!
# The Barnes angular quadrature intertwines the actual two crossings

For every polynomial residue of bounded spin, the finite quadrature
transforms as t ↦ α-t under the triangular Pfaff reflection of its
Taylor moments. This is an exact statement about the quadrature
implemented by the primary solver, not a claim from moment fitting.
-/
namespace AdS4CFT3.MellinOddKKBarnesPolynomialCrossing
open Finset Polynomial
open MellinOddKKCompositionQuadrature (poch prune)
open MellinOddKKChargeReadout (newton₀ moment₀)
open MellinOddKKLeadingBarnesSource (reflect)
open MellinOddKKLeadingWardCrossing (w)
open MellinOddKKBarnesNewtonCoordinates (opposite base_coordinate other_coordinate)
open MellinOddKKBarnesCrossedMoment (reciprocity)

def apply (a:ℚ) (D:ℕ) (P:ℚ→ℚ) (n:ℕ):ℚ:=
  ∑s∈range (D+1),newton₀ (fun m=>P (-(m:ℚ))) s*moment₀ a n s

theorem basis (a:ℚ) (D n k:ℕ) (hk:k≤D):
    apply a D (fun t=>poch t k) n=moment₀ a n k:=by
  unfold apply
  simp only [base_coordinate,ite_mul,one_mul,zero_mul]
  simp [show k<D+1 by omega]
theorem transpose (a:ℚ) (n k s:ℕ) (hs:s≤k):
    opposite a k s*moment₀ a n s=
      ((k.factorial:ℚ)/(n.factorial:ℚ))*(w a k s*moment₀ a s n):=by
  unfold opposite moment₀ w
  rw [Nat.cast_choose ℚ hs,Nat.add_comm s n]
  field_simp <;> ring

theorem reflected_basis {a:ℚ} (positive:0<a) (D n k:ℕ) (hk:k≤D):
    apply a D (fun t=>poch (a-t) k) n=reflect a (fun m=>moment₀ a m k) n:=by
  unfold apply
  simp only [sub_neg_eq_add,other_coordinate]
  rw [prune _ hk (fun s hs _=>by simp [opposite,Nat.choose_eq_zero_of_lt hs])]
  rw [sum_congr rfl (fun s hs=>transpose a n k s (by have:=mem_range.mp hs;omega)),←mul_sum]
  change ((k.factorial:ℚ)/(n.factorial:ℚ))*reflect a (fun m=>moment₀ a m n) k=_
  have E:=reciprocity positive n k
  field_simp;linear_combination -E

theorem mesh_linear (I:Finset ℕ) (v:ℕ→ℚ) (g:ℕ→ℕ→ℚ) (s:ℕ):
    newton₀ (fun m=>∑i∈I,v i*g i m) s=∑i∈I,v i*newton₀ (g i) s:=by
  unfold newton₀;simp only [mul_sum];rw [sum_comm,sum_div]
  apply sum_congr rfl;intro i _
  rw [←mul_div_assoc,mul_sum];congr 1;apply sum_congr rfl;intro m _;ring

theorem apply_linear (a:ℚ) (D n:ℕ) (I:Finset ℕ) (v:ℕ→ℚ) (g:ℕ→ℚ→ℚ):
    apply a D (fun t=>∑i∈I,v i*g i t) n=∑i∈I,v i*apply a D (g i) n:=by
  unfold apply;simp only [mesh_linear (g:=fun i m=>g i (-(m:ℚ))),sum_mul]
  rw [sum_comm];apply sum_congr rfl;intro i _
  rw [mul_sum];apply sum_congr rfl;intro m _;ring

theorem reflect_linear (a:ℚ) (n:ℕ) (I:Finset ℕ) (v:ℕ→ℚ) (g:ℕ→ℕ→ℚ):
    reflect a (fun m=>∑i∈I,v i*g i m) n=∑i∈I,v i*reflect a (g i) n:=by
  unfold MellinOddKKLeadingBarnesSource.reflect;simp only [mul_sum];rw [sum_comm]
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro m _;ring

theorem from_expansion {a:ℚ} (positive:0<a) (D:ℕ) (P:ℚ→ℚ) (v:ℕ→ℚ)
    (W:∀t,P t=∑k∈range (D+1),v k*poch t k) (n:ℕ):
    reflect a (apply a D P) n=apply a D (fun t=>P (a-t)) n:=by
  have left (m:ℕ):apply a D P m=∑k∈range (D+1),v k*moment₀ a m k:=by
    rw [show P=(fun t=>∑k∈range (D+1),v k*poch t k) from funext W,
      apply_linear (g:=fun k t=>poch t k)]
    apply sum_congr rfl;intro k hk;rw [basis _ _ _ _ (by have:=mem_range.mp hk;omega)]
  rw [show apply a D P=(fun m=>∑k∈range (D+1),v k*moment₀ a m k) from funext left,
    reflect_linear (g:=fun k m=>moment₀ a m k)]
  have E:(fun t=>P (a-t))=(fun t=>∑k∈range (D+1),v k*poch (a-t) k):=funext (fun t=>W (a-t))
  rw [E,apply_linear (g:=fun k t=>poch (a-t) k)]
  apply sum_congr rfl;intro k hk;rw [reflected_basis positive _ _ _ (by have:=mem_range.mp hk;omega)]

theorem rising_at (n:ℕ) (t:ℚ):(ascPochhammer ℚ n).eval t=poch t n:=by
  induction n with
  | zero=>simp [poch]
  | succ n ih=>rw [ascPochhammer_succ_right,eval_mul,eval_add,eval_X,eval_natCast,ih,poch];ring

theorem spanning (D:ℕ) (P:ℚ[X]) (degree:P.natDegree≤D):
    ∃v:ℕ→ℚ,∀t,P.eval t=∑k∈range (D+1),v k*poch t k:=by
  induction D generalizing P with
  | zero=>
    refine ⟨fun _=>P.coeff 0,fun t=>?_⟩
    calc _=P.coeff 0:=by conv_lhs=>rw [eq_C_of_natDegree_eq_zero (show P.natDegree=0 by omega),eval_C]
         _=_:=by simp [poch]
  | succ D ih=>
    let U:=ascPochhammer ℚ (D+1)
    let z:=P.coeff (D+1)
    let Q:=P-C z*U
    have deg:U.natDegree=D+1:=ascPochhammer_natDegree ..
    have top:U.coeff (D+1)=1:=by rw [←deg];exact monic_ascPochhammer ..
    have small:Q.natDegree≤D:=by
      apply natDegree_le_iff_coeff_eq_zero.mpr;intro i hi
      change (P-C z*U).coeff i=0;rw [coeff_sub,coeff_C_mul]
      by_cases eq:i=D+1
      · subst i;simp [z,top]
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt degree (by omega)),
          coeff_eq_zero_of_natDegree_lt (p:=U) (by omega)];ring
    obtain ⟨v,subtracted⟩:=ih Q small
    refine ⟨fun i=>if i=D+1 then z else v i,fun t=>?_⟩
    rw [sum_range_succ];simp only [if_pos rfl]
    have base:(∑i∈range (D+1),(if i=D+1 then z else v i)*poch t i)=Q.eval t:=by
      rw [subtracted];apply sum_congr rfl;intro i hi;rw [if_neg (Nat.ne_of_lt (mem_range.mp hi))]
    rw [base];simp only [Q,eval_sub,eval_mul,eval_C,U,rising_at,ite_true];ring_nf <;> simp

theorem polynomial {a:ℚ} (positive:0<a) (D:ℕ) {P:ℚ[X]} (degree:P.natDegree≤D) (n:ℕ):
    reflect a (apply a D P.eval) n=apply a D (fun t=>P.eval (a-t)) n:=by
  obtain ⟨v,W⟩:=spanning D P degree
  exact from_expansion positive D P.eval v W n
#print axioms polynomial
end AdS4CFT3.MellinOddKKBarnesPolynomialCrossing
