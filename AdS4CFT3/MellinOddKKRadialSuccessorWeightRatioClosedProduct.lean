import AdS4CFT3.MellinOddKKRadialSuccessorWeightRatioRegularIterate
/-!
# Closed finite product of the actual regular radial-successor weights

The product in the already checked iterCoefficient is evaluated by
the original finite falling-spin factor and five contiguous rising
ladders. This new identity is purely algebraic; it never divides by
an angular readout and does not change the original physical
normalization or assert the pending clipped branch.
-/
namespace AdS4CFT3.MellinOddKKRadialSuccessorWeightRatio
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (poch_front)
noncomputable section

def closedProduct (A:ℚ) (J s:ℕ):ℚ:=
    (J.descFactorial (2*s):ℚ)*poch (A-1/2) s*poch (A+J-s+1/2) s/
      (poch A s*poch ((J:ℚ)-2*(s:ℚ)+1/2) (2*s)*poch (A+J-s) s)

theorem poch_tail_two (b:ℚ) (n:ℕ):
    poch b (n+2)=(b+n)*(b+n+1)*poch b n:=by
  rw [show n+2=n+1+1 by omega,poch,poch]
  push_cast
  ring

-- Abstract factor composition, avoiding any normalization of large
-- polynomial denominators. This works even when a factor vanishes.
theorem quotient_factorization (u v x a b₁ b₂ y f p q U V W:ℚ):
    u*f*(v*p)*(x*q)/(a*U*(b₁*b₂*V)*(y*W))=
      (u*v*x/(a*b₁*b₂*y))*(f*p*q/(U*V*W)):=by
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem closedProduct_succ (A:ℚ) (J s:ℕ) (HJ:2≤J):
    closedProduct A J (s+1)=successorK A J*closedProduct (A+1) (J-2) s:=by
  let b:ℚ:=(J:ℚ)-2*(s:ℚ)-3/2
  let c:ℚ:=A+J-s-1/2
  let t:ℚ:=A+J-s-1
  unfold closedProduct successorK
  rw [falling_shift J s HJ,poch_front (A-1/2) s,poch_front A s,
    Nat.cast_sub HJ]
  simp only [Nat.cast_mul,Nat.cast_sub (by omega:1≤J),Nat.cast_succ,
    Nat.cast_zero,zero_add,show (1:ℚ)+1=2 by norm_num]
  rw [show A+(J:ℚ)-((s:ℚ)+1)+1/2=c by unfold c;ring,
    show (J:ℚ)-2*((s:ℚ)+1)+1/2=b by unfold b;ring,
    show A+(J:ℚ)-((s:ℚ)+1)=t by unfold t;ring,
    show A-1/2+1=A+1-1/2 by ring,
    show A+1+((J:ℚ)-2)-(s:ℚ)+1/2=c by unfold c;ring,
    show ((J:ℚ)-2)-2*(s:ℚ)+1/2=b by unfold b;ring,
    show A+1+((J:ℚ)-2)-(s:ℚ)=t by unfold t;ring]
  rw [show 2*(s+1)=2*s+2 by omega,poch_tail_two b (2*s),
    show poch c (s+1)=(c+s)*poch c s by rfl,
    show poch t (s+1)=(t+s)*poch t s by rfl,
    show c+(s:ℚ)=A+J-1/2 by unfold c;ring,
    show t+(s:ℚ)=A+J-1 by unfold t;ring,
    show b+((2*s:ℕ):ℚ)+1=(J:ℚ)-1/2 by unfold b;push_cast;ring,
    show b+((2*s:ℕ):ℚ)=(J:ℚ)-3/2 by unfold b;push_cast;ring]
  exact quotient_factorization ((J:ℚ)*(J-1)) (A-1/2) (A+J-1/2) A
    ((J:ℚ)-3/2) ((J:ℚ)-1/2) (A+J-1) ((J-2).descFactorial (2*s):ℚ)
    (poch (A+1-1/2) s) (poch c s) (poch (A+1) s) (poch b (2*s)) (poch t s)

theorem successor_product_closed (A:ℚ) (J s:ℕ) (HJ:2*s≤J):
    (∏j∈range s,successorK (A+j) (J-2*j))=closedProduct A J s:=by
  induction s generalizing A J with
  | zero=>norm_num [closedProduct,poch]
  | succ s ih=>
    rw [successor_product,ih (A+1) (J-2) (by omega),
      closedProduct_succ A J s (by omega)]

-- New independent short direct kernel check.
end
end AdS4CFT3.MellinOddKKRadialSuccessorWeightRatio
