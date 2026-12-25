import AdS4CFT3.MellinOddKKRadialSuccessorWeightRatioRegularOuter
/-!
# Exact repeated regular radial shift to the leading original shell

Iterate the verified physical one-step weighted-shell identity.
The accumulated coefficient is an explicit finite product of
depth-independent scalar K factors and one contiguous ladder.
The leading shifted readout remains the original physical one;
nothing is fitted by extrapolating spin samples. The regular
incoming domain is preserved at each step.
-/
namespace AdS4CFT3.MellinOddKKRadialSuccessorWeightRatio
open Finset
open MellinOddKKCompositionQuadrature (poch)
noncomputable section

def iterCoefficient (A:ℚ) (J s:ℕ):ℚ:=
    (-1:ℚ)^s*poch ((J:ℚ)-2*(s:ℚ)+1/2) s/(s.factorial:ℚ)*
      ∏t∈range s,successorK (A+t) (J-2*t)

attribute [local irreducible] weighted successorK

theorem successor_product (A:ℚ) (J s:ℕ):
    (∏t∈range (s+1),successorK (A+t) (J-2*t))=
      successorK A J*(∏t∈range s,successorK (A+1+t) (J-2-2*t)):=by
  rw [prod_range_succ']
  simp only [Nat.cast_zero,add_zero,mul_zero,Nat.sub_zero]
  rw [mul_comm]
  congr 1
  apply prod_congr rfl
  intro t ht
  rw [show A+((t+1:ℕ):ℚ)=A+1+(t:ℚ) by push_cast;ring,
    show J-2*(t+1)=J-2-2*t by omega]

theorem iterCoefficient_zero (A:ℚ) (J:ℕ):iterCoefficient A J 0=1:=by
  norm_num [iterCoefficient,poch]

theorem iterCoefficient_succ (A:ℚ) (J s:ℕ) (HJ:2≤J):
    iterCoefficient A J (s+1)=
      (-successorK A J*((J:ℚ)-s-3/2)/(s+1))*
        iterCoefficient (A+1) (J-2) s:=by
  have F:((s.factorial:ℚ))≠0:=by exact_mod_cast Nat.factorial_ne_zero s
  have P:((s:ℚ)+1)≠0:=by positivity
  unfold iterCoefficient
  rw [successor_product,pow_succ,Nat.cast_sub HJ]
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Nat.cast_zero,zero_add,
    show (1:ℚ)+1=2 by norm_num]
  rw [show (J:ℚ)-2*((s:ℚ)+1)+1/2=J-2*(s:ℚ)-3/2 by ring,
    show ((J:ℚ)-2)-2*(s:ℚ)+1/2=J-2*(s:ℚ)-3/2 by ring,
    show poch ((J:ℚ)-2*(s:ℚ)-3/2) (s+1)=
      ((J:ℚ)-s-3/2)*poch (J-2*(s:ℚ)-3/2) s by
      rw [poch,show (J:ℚ)-2*(s:ℚ)-3/2+s=J-s-3/2 by ring]]
  field_simp [F,P] <;> ring

theorem weighted_regular_iterate {A:ℚ} (HA:1/2<A) (J d s L:ℕ)
    (D:s≤d) (Hreg:2*d≤J):
    weighted A J d s L=
      iterCoefficient A J s*weighted (A+s) (J-2*s) (d-s) 0 L:=by
  induction s generalizing A J d with
  | zero =>
    rw [iterCoefficient_zero]
    simp only [Nat.cast_zero,add_zero,mul_zero,Nat.sub_zero,one_mul]
  | succ s ih =>
    have Hd:1≤d:=by omega
    have Hj:2≤J:=by omega
    have T:=weighted_regular_shift HA J (d-1) s L (by omega) (by omega)
    rw [Nat.sub_add_cancel Hd] at T
    have U:=ih (A:=A+1) (J:=J-2) (d:=d-1) (by linarith) (by omega) (by omega)
    rw [T,U,iterCoefficient_succ A J s Hj,
      show A+1+(s:ℚ)=A+((s+1:ℕ):ℚ) by push_cast;ring,
      show J-2-2*s=J-2*(s+1) by omega,
      show d-1-s=d-(s+1) by omega]
    ac_rfl

-- Direct kernel compile, no separate transitive axiom traversal.
end
end AdS4CFT3.MellinOddKKRadialSuccessorWeightRatio
