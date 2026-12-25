import AdS4CFT3.MellinOddKKFirstRadialMarkedCoefficients
/-!
# Absolute normalized angular polynomials of the two first-depth shells

All six r=0 mark coordinates with j≤2 and k≤j are evaluated as
polynomials in the Taylor displacement x from spin s=J−2.
The sole r=1 coordinate has the same lowest spin and a quadratic
denominator ladder. These identities retain the actual opposite
Newton signs; they are not inferred from two Taylor samples.
-/
namespace AdS4CFT3.MellinOddKKFirstRadialMarkPolynomials
open Finset Polynomial
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKMarkedCollinearPolynomial (mark evaluation)
noncomputable section

def P (A:ℚ) (s x:ℕ):ℚ:=A+s+x

def Cwidth (A:ℚ) (s x:ℕ):ℚ:=2*A+2*s+x

theorem six (A:ℚ) (j x:ℕ):
    let s:=2*j
    let J:=s+2
    let P₀:=P A s x
    let C₀:=Cwidth A s x
    (mark A s J J 0 0).eval (x:ℚ)=(x:ℚ)*(x-1) ∧
    (mark A s J J 1 0).eval (x:ℚ)=-(x:ℚ)*P₀ ∧
    (mark A s J J 1 1).eval (x:ℚ)=-(x:ℚ)*(C₀+1) ∧
    (mark A s J J 2 0).eval (x:ℚ)=P₀*(P₀+1) ∧
    (mark A s J J 2 1).eval (x:ℚ)=P₀*(C₀+1) ∧
    (mark A s J J 2 2).eval (x:ℚ)=C₀*(C₀+1):=by
  let s:=2*j
  let J:=s+2
  change (mark A s J J 0 0).eval (x:ℚ)=(x:ℚ)*(x-1) ∧
    (mark A s J J 1 0).eval (x:ℚ)=-(x:ℚ)*P A s x ∧
    (mark A s J J 1 1).eval (x:ℚ)=-(x:ℚ)*(Cwidth A s x+1) ∧
    (mark A s J J 2 0).eval (x:ℚ)=P A s x*(P A s x+1) ∧
    (mark A s J J 2 1).eval (x:ℚ)=P A s x*(Cwidth A s x+1) ∧
    (mark A s J J 2 2).eval (x:ℚ)=Cwidth A s x*(Cwidth A s x+1)
  have E:(-1:ℚ)^s=1:=by unfold s;rw [pow_mul];norm_num
  have E1:(-1:ℚ)^(s+1)=-1:=by rw [pow_succ,E];norm_num
  have E2:(-1:ℚ)^J=1:=by unfold J;rw [pow_add,E];norm_num
  have H1:J-1=s+1:=by unfold J;omega
  have H2:J-2=s:=by unfold J;omega
  have H3:J-s=2:=by unfold J;omega
  have H4:s+1-s=1:=by omega
  have H5:J-(s+1)=1:=by unfold J;omega
  constructor
  · unfold mark
    simp only [eval_mul,eval_C,evaluation,Nat.sub_zero,Nat.sub_self,H3,E2,
      descPochhammer_succ_eval,descPochhammer_zero,eval_one,poch,Nat.cast_succ,Nat.cast_zero,zero_add,one_mul,mul_one]
    try rw [show (J:ℚ)=(s:ℚ)+2 by unfold J;push_cast;ring]
    ring
  constructor
  · unfold mark P
    simp only [eval_mul,eval_C,evaluation,Nat.sub_zero,Nat.sub_self,H1,H4,E1,
      descPochhammer_succ_eval,descPochhammer_zero,eval_one,poch,Nat.cast_succ,Nat.cast_zero,zero_add,one_mul,mul_one]
    try rw [show (J:ℚ)=(s:ℚ)+2 by unfold J;push_cast;ring]
    ring
  constructor
  · unfold mark Cwidth
    simp only [eval_mul,eval_C,evaluation,Nat.sub_self,H1,H4,H5,E1,
      descPochhammer_succ_eval,descPochhammer_zero,eval_one,poch,Nat.cast_succ,Nat.cast_zero,zero_add,one_mul,mul_one,Nat.cast_add,Nat.cast_one]
    try rw [show (J:ℚ)=(s:ℚ)+2 by unfold J;push_cast;ring]
    ring
  constructor
  · unfold mark P
    simp only [eval_mul,eval_C,evaluation,Nat.sub_zero,Nat.sub_self,H2,E,
      descPochhammer_zero,eval_one,poch,Nat.cast_zero,zero_add,one_mul,mul_one,Nat.cast_one]
    try rw [show (J:ℚ)=(s:ℚ)+2 by unfold J;push_cast;ring]
    ring
  constructor
  · unfold mark P Cwidth
    simp only [eval_mul,eval_C,evaluation,H1,H2,H5,Nat.sub_self,E,
      descPochhammer_zero,eval_one,poch,Nat.cast_zero,zero_add,one_mul,mul_one,Nat.cast_add,Nat.cast_one]
    try rw [show (J:ℚ)=(s:ℚ)+2 by unfold J;push_cast;ring]
    ring
  · unfold mark Cwidth
    simp only [eval_mul,eval_C,evaluation,H2,Nat.sub_self,H3,E,
      descPochhammer_zero,eval_one,poch,Nat.cast_zero,zero_add,one_mul,mul_one,Nat.cast_one]
    try rw [show (J:ℚ)=(s:ℚ)+2 by unfold J;push_cast;ring]
    ring

theorem unmarked (A:ℚ) (j x:ℕ):
    let s:=2*j
    (mark A s (s+2) s 0 0).eval (x:ℚ)=Cwidth A s x*(Cwidth A s x+1):=by
  let s:=2*j
  change (mark A s (s+2) s 0 0).eval (x:ℚ)=_
  have E:(-1:ℚ)^s=1:=by unfold s;rw [pow_mul];norm_num
  unfold mark Cwidth
  simp only [eval_mul,eval_C,evaluation,Nat.sub_zero,Nat.sub_self,Nat.add_sub_cancel_left,E,
    descPochhammer_zero,eval_one,poch,Nat.cast_zero,Nat.cast_one,zero_add,one_mul,mul_one]
  ring

#print axioms six
#print axioms unmarked
end
end AdS4CFT3.MellinOddKKFirstRadialMarkPolynomials
