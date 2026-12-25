import AdS4CFT3.M2DunklFiniteContacts
import AdS4CFT3.M2Dunkl
/-! # Actual restriction of the many-color Dunkl operators to rank two
On a polynomial in d=(x₀−x₁)/2, the relative lowering operator is
D₀−D₁, not (D₀−D₁)/2. Its even/odd coefficients reproduce the
earlier independent parity-block realization on every monomial.
This fixes the parameter *convention* at N=2 without assuming the
same microscopic mass parameter at every rank. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset MvPolynomial
def halfScalar:Wave 2:=C (1/2:ℂ)
def relGap:Wave 2:=halfScalar*(X (0:Fin 2)-X (1:Fin 2))
def lowering (c:ℂ):Wave 2→ₗ[ℂ]Wave 2:=D c 0-D c 1

theorem twice_half_scalar:(2:Wave 2)*halfScalar=1:=by
  unfold halfScalar
  rw [←map_ofNat (C:ℂ→+*Wave 2) 2,←map_mul];norm_num

theorem exchange_gap:exchange (0:Fin 2) 1 relGap= -relGap:=by
  unfold relGap halfScalar;rw [map_mul,map_sub,show exchange (0:Fin 2) 1 (C (1/2:ℂ))=C (1/2:ℂ) from (exchange _ _).commutes _]
  simp [exchange];ring

theorem separation_is_twice_gap:separation (0:Fin 2) 1=2*relGap:=by
  rw [relGap,←mul_assoc,twice_half_scalar,one_mul];rfl

theorem even_is_unexchanged (n:ℕ):exchange (0:Fin 2) 1 (relGap^(2*n))=relGap^(2*n):=by
  rw [map_pow,exchange_gap,pow_mul,pow_mul];simp

theorem odd_changes_sign (n:ℕ):exchange (0:Fin 2) 1 (relGap^(2*n+1))= -(relGap^(2*n+1)):=by
  rw [pow_succ,map_mul,even_is_unexchanged,exchange_gap,mul_neg]

theorem even_divided_zero (n:ℕ):delta (0:Fin 2) 1 (relGap^(2*n))=0:=
  annihilates_symmetric _ _ _ (even_is_unexchanged n)

theorem exact_odd_divided (n:ℕ):delta (0:Fin 2) 1 (relGap^(2*n+1))=relGap^(2*n):=by
  apply mul_left_cancel₀ (separation_ne (show (0:Fin 2)≠1 by decide))
  change separation (0:Fin 2) 1*divided 0 1 _=_
  rw [divisible_identity,odd_changes_sign,separation_is_twice_gap,pow_succ];ring

theorem gap_slopes:pderiv (0:Fin 2) relGap=halfScalar ∧ pderiv (1:Fin 2) relGap= -halfScalar:=by
  unfold relGap halfScalar
  constructor <;>simp [pderiv_C_mul,pderiv_X,Pi.single_apply]

theorem relative_derivative (m:ℕ):
    pderiv (0:Fin 2) (relGap^m)-pderiv (1:Fin 2) (relGap^m)=(m:Wave 2)*relGap^(m-1):=by
  rw [pderiv_pow,pderiv_pow,gap_slopes.1,gap_slopes.2]
  linear_combination (m:Wave 2)*relGap^(m-1)*twice_half_scalar

theorem lowers_on_general (c:ℂ)(P:Wave 2):
    lowering c P=pderiv (0:Fin 2) P-pderiv (1:Fin 2) P-2*C c*delta 0 1 P:=by
  change D c 0 P-D c 1 P=_
  rw [action_at,action_at,Fin.sum_univ_two,Fin.sum_univ_two]
  have z(i:Fin 2):delta i i P=0:=by simp [delta,divided]
  rw [z,z,zero_add,add_zero,delta_neg_on_reverse 0 1 P];ring

theorem true_even_lowering (c:ℂ)(n:ℕ):lowering c (relGap^(2*n))=
    (2*n:ℕ)*relGap^(2*n-1):=by
  rw [lowers_on_general,relative_derivative,even_divided_zero,mul_zero,sub_zero]

theorem true_odd_lowering (c:ℂ)(n:ℕ):lowering c (relGap^(2*n+1))=
    (((2*n+1:ℕ):Wave 2)-2*C c)*relGap^(2*n):=by
  rw [lowers_on_general,relative_derivative,exact_odd_divided,Nat.add_sub_cancel]; push_cast;ring

/-- The old parity-vector Y block and the independently defined
full root-system D₀−D₁ have the same odd coefficient. -/
theorem parity_block_match (c:ℝ)(n:ℕ):
    lowering (c:ℂ) (relGap^(2*n+1))=C (((2*(n:ℝ)+1-2*c):ℝ):ℂ)*relGap^(2*n) ∧
    M2Dunkl.act (M2Dunkl.h₀ c) (M2Dunkl.y c) (M2Dunkl.ket 1 n)=
      (2*(n:ℝ)+1-2*c) • M2Dunkl.ket 0 n:=by
  constructor
  · rw [true_odd_lowering];push_cast;simp only [map_sub,map_add,map_mul,map_one,map_ofNat,C_eq_natCast]
  · simpa using M2Dunkl.derivative_odd c (n:ℤ)

#print axioms true_even_lowering
#print axioms parity_block_match
end AdS4CFT3.M2DunklFinite

