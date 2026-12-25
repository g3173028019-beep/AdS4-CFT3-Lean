import AdS4CFT3.MellinOddGravityJetNorm
import AdS4CFT3.MellinEvenKKMackQ
/-! # Exact Newton quadrature at arbitrary (not bounded) Mack spin

The alternating Newton formula recovers the shifted Pochhammer-basis
coefficient at every polynomial degree. This removes a finite sample
cutoff from the Barnes projection of the odd 22pp conformal descendants. -/
namespace AdS4CFT3.MellinOddGravityNewton
open Finset Polynomial MellinMackMoments MellinEvenKKMack MellinEvenKKPolyBarnes
open MellinEvenKKNewton (newton)
noncomputable section
theorem sign (k n:ℕ)(h:k≤n):(-1:ℂ)^k=(-1:ℂ)^n*(-1:ℂ)^(n-k):=by
  conv_rhs=>lhs;rw [←Nat.add_sub_of_le h,pow_add]
  rw [mul_assoc,←mul_pow];simp
theorem kill (P:ℂ[X])(l:ℕ)(h:P.natDegree<l):
    newton (fun r:ℕ=>P.eval (r:ℂ)) l=0:=by
  have q:=congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt h) (0:ℂ)
  rw [fwdDiff_iter_eq_sum_shift] at q
  simp only [nsmul_one,zero_add,Pi.zero_apply,zsmul_eq_mul,Int.cast_mul,Int.cast_pow,
    Int.cast_neg,Int.cast_one,Int.cast_natCast] at q
  unfold newton;rw [←zero_div (l.factorial:ℂ)];congr 1
  rw [←mul_zero ((-1:ℂ)^l),←q,mul_sum]
  apply sum_congr rfl;intro j hj;rw [sign j l (by have :=mem_range.mp hj;omega)];ring
theorem neg (k i:ℕ):rise (-(k:ℂ)) i=(-1:ℂ)^i*(k.descFactorial i:ℂ):=by
  induction i with
  | zero=>simp [rise]
  | succ i ih=>
    rw [rise,ih,pow_succ,Nat.descFactorial_succ];push_cast
    by_cases h:i≤k
    · rw [Nat.cast_sub h];ring
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge h)];simp
theorem delta (i l:ℕ):newton (fun r:ℕ=>rise (-(r:ℂ)) i) l=if i=l then 1 else 0:=by
  by_cases e:i=l
  · subst i;rw [if_pos rfl];unfold newton;simp_rw [neg]
    rw [sum_eq_single l]
    · rw [Nat.choose_self,Nat.descFactorial_self];push_cast
      rw [mul_one,←mul_assoc,←mul_pow];simp [Nat.factorial_ne_zero]
    · intro j hj h;rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by have :=mem_range.mp hj;omega)];simp
    · simp
  · rw [if_neg e];by_cases h:i<l
    · have p:=kill (MellinEvenKKMack.rising (-X) i) l ((rising_bound (-X) (by simp) i).trans_lt h)
      simpa [rising_eval] using p
    · unfold newton;apply div_eq_zero_iff.mpr;left;apply sum_eq_zero;intro j hj
      dsimp only;rw [neg,Nat.descFactorial_eq_zero_iff_lt.mpr (by have :=mem_range.mp hj;omega)];simp
theorem coords (c:ℂ)(P:ℂ[X])(N:ℕ)(w:ℕ→ℂ)
    (e:∀v:ℂ,P.eval v=∑i∈range (N+1),w i*rise (c+v) i)(l:ℕ)(hl:l≤N):
    newton (fun r:ℕ=>P.eval (-c-r)) l=w l:=by
  have q:(fun r:ℕ=>P.eval (-c-r))=fun r:ℕ=>∑i∈range (N+1),w i*rise (-(r:ℂ)) i:=by
    funext r;rw [e,show c+(-c-(r:ℂ))= -r by ring]
  rw [q]
  have ex:newton (fun r:ℕ=>∑i∈range (N+1),w i*rise (-(r:ℂ)) i) l=
      ∑i∈range (N+1),w i*newton (fun r:ℕ=>rise (-(r:ℂ)) i) l:=by
    unfold newton;simp only [mul_sum,sum_div];rw [sum_comm]
    apply sum_congr rfl;intro i hi;apply sum_congr rfl;intro j hj;ring
  rw [ex];simp_rw [delta];simp [hl]
theorem expand (c:ℚ)(P:ℂ[X])(N:ℕ)(deg:P.natDegree≤N)(f:ℕ→ℚ)
    (hf:∀j:ℕ,j≤N→P.eval (-(c:ℂ)-j)=(f j:ℂ))(z:ℂ):
    P.eval z=∑i∈range (N+1),((newton f i:ℚ):ℂ)*rise ((c:ℂ)+z) i:=by
  obtain ⟨w,e⟩:=spanning c N P deg
  rw [e];apply sum_congr rfl;intro i hi
  have le:i≤N:=by have :=mem_range.mp hi;omega
  rw [←coords c P N w e i le];unfold newton;push_cast
  congr 2;apply sum_congr rfl;intro j hj;rw [hf _ (by have :=mem_range.mp hj;omega)]
#print axioms expand
end
end AdS4CFT3.MellinOddGravityNewton
