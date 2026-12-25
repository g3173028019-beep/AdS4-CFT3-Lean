import AdS4CFT3.MellinOddKKDescendantTaylorPolynomial
/-!
# Exact three marked coefficients of the original depth-one shell

The four-leg profile at d=1 is quadratic in the column node.
The actual finite Newton coefficients, including their binomial
multiplicities from the Mack polynomial, are calculated directly.
At r=1 the mark depth vanishes so the sole coefficient is one.
The beta moments retain the exact half-integer transverse width.
-/
namespace AdS4CFT3.MellinOddKKFirstRadialMarkedCoefficients
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKBandLimitedDescendant (coeff)
open MellinOddKKDescendantColumnMarker (delta)
open MellinOddKKDescendantColumnProfile (profile)
open MellinOddKKDirichletNodeFunctional (B)
noncomputable section

theorem top {A:ℚ} (h:0<A) (J:ℕ):coeff J 1 0 A=(A+J)/A:=by
  norm_num [coeff,delta,profile,poch]
  field_simp [h.ne']

theorem middle {A:ℚ} (h:0<A) (J:ℕ):coeff J 1 1 A=(J:ℚ)*(J-1)/A^2:=by
  norm_num [coeff,delta,profile,poch,sum_range_succ]
  field_simp [h.ne'] <;> ring

theorem choose_twice (J:ℕ) (h:2≤J):2*(J.choose 2:ℚ)=(J:ℚ)*(J-1):=by
  have F:(J.factorial:ℚ)=(J:ℚ)*((J:ℚ)-1)*((J-2).factorial:ℚ):=by
    conv_lhs=>rw [show J=(J-2+1)+1 by omega,Nat.factorial_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_mul]
    push_cast
    rw [Nat.cast_sub h]
    ring
  have G:((J.choose 2:ℕ):ℚ)*((2:ℕ).factorial:ℚ)*((J-2).factorial:ℚ)=J.factorial:=by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  rw [F] at G
  norm_num at G
  rcases G with G|G
  · linarith
  · exact (Nat.factorial_ne_zero _ G).elim

theorem bottom {A:ℚ} (h:0<A) (J:ℕ) (J0:2≤J):
    coeff J 1 2 A=-(J:ℚ)*(J-1)/A^2:=by
  norm_num [coeff,delta,profile,poch,sum_range_succ]
  have G:=choose_twice J J0
  field_simp [h.ne'] <;> linear_combination -G

theorem unmarked (A:ℚ) (M:ℕ):coeff M 0 0 A=1:=by
  norm_num [coeff,delta,profile,poch]

theorem beta_one {T:ℚ} (h:0<T):B T T 1 0=1/2:=by
  norm_num [B,poch]
  field_simp [h.ne'] <;> norm_num

theorem beta_two {A:ℚ} (h:1/2<A):
    B (A-1/2) (A-1/2) 2 0=(A+1/2)/(4*A):=by
  have A0:0<A:=by linarith
  have B0:0<A-1/2:=by linarith
  norm_num [B,poch]
  rw [show A-1/2+(A-1/2)=2*A-1 by ring,show 2*A-1+1=2*A by ring]
  have H:2*A-1≠0:=by linarith
  field_simp [A0.ne',H] <;> ring_nf
  have H1:-1+A*2≠0:=by linarith
  field_simp [H1] <;> ring

#print axioms bottom
#print axioms beta_two
end
end AdS4CFT3.MellinOddKKFirstRadialMarkedCoefficients
