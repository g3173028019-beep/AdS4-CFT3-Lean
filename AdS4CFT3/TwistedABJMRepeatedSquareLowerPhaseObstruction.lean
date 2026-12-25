import AdS4CFT3.TwistedABJMUnitSquareReality
import AdS4CFT3.TwistedABJMGenericSameChiralityMatching
/-! # Phase obstruction to the five-active repeated-lower square
At the repeated lower root z, the derivative row imposes
z^k(-K)M(t)=1. The true regular exterior upper row instead
imposes τ(z t)^k M(t)^2 M(t Y₀Y₂)=1, while the original
Cartan determinant fixes τ³(Y₀Y₁)^k t^k=1. Eliminating
the common scale gives τ t^k M(t)M(tY₀Y₂)=−K.
With physical unit fugacities and positive k all the factors
except τ t^k are real and nonzero. Thus τ^4(Y₀Y₁)^(2k)=1.
At any finite-order τ and generic principal chemistry this is
impossible. This scalar mechanism is independent of branch
rates; its true original rank-three derivative row and regular
exterior coefficient bridge is supplied separately. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

theorem repeated_lower_square_eliminate_scale {z t K a b τ:ℂ}{k:ℕ}
    (E:z^k*(-K)*a=1)(F:τ*(z*t)^k*(a^2*b)=1):
    τ*t^k*a*b=-K:=by
  have N:z^k*a≠0:=by
    intro H
    have W:z^k*(-K)*a=0:=by
      calc
        _=(z^k*a)*(-K):=by ring
        _=0:=by rw [H,zero_mul]
    rw [E] at W
    exact one_ne_zero W
  apply mul_left_cancel₀ N
  rw [mul_pow] at F
  linear_combination F-E

theorem repeated_lower_phase_forces_resonance
    {Y:Flavors}(U:∀a,‖Y a‖=1)(R:SquareFlavorRegular Y)
    {τ z t:ℂ}(uτ:‖τ‖=1){k:ℕ}(hk:0<k)
    (H:regular Y t)(J:regular Y (t*Y 0*Y 2))
    (T:τ^3*(Y 0*Y 1)^k*t^k=1)
    (E:z^k*(-squareFlavorK Y)*matter Y t=1)
    (F:τ*(z*t)^k*((matter Y t)^2*matter Y (t*Y 0*Y 2))=1):
    τ^4*(Y 0*Y 1)^(2*k)=1:=by
  have Eq:=repeated_lower_square_eliminate_scale E F
  have V:=congrArg norm T
  simp only [norm_mul,norm_pow,uτ,U,one_pow,one_mul,norm_one] at V
  have ut:‖t‖=1:=by
    rcases lt_trichotomy ‖t‖ 1 with L|L|L
    · have C:=pow_lt_pow_left₀ L (norm_nonneg t) hk.ne'
      rw [V,one_pow] at C
      exact (lt_irrefl 1 C).elim
    · exact L
    · have C:=pow_lt_pow_left₀ L zero_le_one hk.ne'
      rw [V,one_pow] at C
      exact (lt_irrefl 1 C).elim
  have us:‖t*Y 0*Y 2‖=1:=by rw [norm_mul,norm_mul,ut,U,U,one_mul,one_mul]
  have A:=actual_unit_matter_conj U R.balanced ut H
  have B:=actual_unit_matter_conj U R.balanced us J
  have K:conj (-squareFlavorK Y)=-squareFlavorK Y:=by rw [map_neg,squareFlavorK_unit_conj U R]
  have P:=real_product_phase (torus_matter_nz _ _ H R.ny) (torus_matter_nz _ _ J R.ny) A B K Eq
  have up:‖τ*t^k‖=1:=by rw [norm_mul,norm_pow,uτ,ut,one_pow,one_mul]
  have S:=unit_real_phase_square up P
  have Z:τ^2*(Y 0*Y 1)^k*(τ*t^k)=1:=by linear_combination T
  have V:=congrArg (fun x:ℂ=>x^2) Z
  rw [one_pow,mul_pow,mul_pow,S,mul_one,←pow_mul,←pow_mul,Nat.mul_comm k 2] at V
  exact V

theorem repeated_lower_generic_phase_impossible
    {Y:Flavors}(U:∀a,‖Y a‖=1)(R:SquareFlavorRegular Y)(M:BalancedMonomialOnly Y)
    {τ z t:ℂ}{k s:ℕ}(hk:0<k)(hs:0<s)(Tτ:τ^s=1)
    (H:regular Y t)(J:regular Y (t*Y 0*Y 2))
    (T:τ^3*(Y 0*Y 1)^k*t^k=1)
    (E:z^k*(-squareFlavorK Y)*matter Y t=1)
    (F:τ*(z*t)^k*((matter Y t)^2*matter Y (t*Y 0*Y 2))=1):False:=by
  have V:=congrArg norm Tτ
  rw [norm_pow,norm_one] at V
  have uτ:‖τ‖=1:=by
    rcases lt_trichotomy ‖τ‖ 1 with L|L|L
    · have C:=pow_lt_pow_left₀ L (norm_nonneg τ) hs.ne'
      rw [V,one_pow] at C;exact (lt_irrefl 1 C).elim
    · exact L
    · have C:=pow_lt_pow_left₀ L zero_le_one hs.ne'
      rw [V,one_pow] at C;exact (lt_irrefl 1 C).elim
  have D:=repeated_lower_phase_forces_resonance U R uτ hk H J T E F
  have D':(Y 0*Y 1)^(2*k*s)=1:=by
    have W:=congrArg (fun x:ℂ=>x^s) D
    rw [one_pow,mul_pow,←pow_mul (τ),Nat.mul_comm 4 s,pow_mul,Tτ,one_pow,one_mul,←pow_mul] at W
    exact W
  exact generic_denominator_power_product_ne_one M (m:=1) (n:=1) (by decide)
    (Nat.mul_pos (Nat.mul_pos (show 0<2 by decide) hk) hs) (by simpa using D')

#print axioms repeated_lower_phase_forces_resonance
#print axioms repeated_lower_generic_phase_impossible
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
