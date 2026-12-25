import AdS4CFT3.TwistedABJMRepeatedSquareLowerPhaseObstruction
/-! # Dual phase obstruction for a repeated upper square root
For a repeated upper root z and regular exterior lower label,
t=z/ξ_e, the genuine equations to establish are
τ z^k K M(t)=1, (z/t)^k M(t)^2 M(tY₁Y₂)=1 and
τ³(Y₀Y₁)^k t^k=1. Their elimination is the dual of the
lower duplicate, but the Chern-Simons and topological factors
are different. The result M(t)M(tY₁Y₂)=τ t^k K forces the
same resonance τ⁴(Y₀Y₁)^(2k)=1 for unit chemical phases.
This remains a scalar theorem until its true original upper
derivative and exterior row identities are integrated. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

theorem repeated_upper_square_eliminate_scale {z t K a b τ:ℂ}{k:ℕ}
    (nt:t≠0)(E:τ*z^k*K*a=1)(F:(z/t)^k*(a^2*b)=1):
    a*b=τ*t^k*K:=by
  have N:z^k*a≠0:=by
    intro H
    have V:τ*K*(z^k*a)=1:=by linear_combination E
    rw [H,mul_zero] at V
    exact zero_ne_one V
  rw [div_pow] at F
  have P: z^k*(a^2*b)=t^k:=by
    have H:(z^k*(a^2*b))/(t^k)=1:=by simpa only [div_mul_eq_mul_div] using F
    simpa only [one_mul] using (div_eq_iff (pow_ne_zero k nt)).mp H
  apply mul_left_cancel₀ N
  linear_combination P-t^k*E

theorem repeated_upper_phase_forces_resonance
    {Y:Flavors}(U:∀a,‖Y a‖=1)(R:SquareFlavorRegular Y)
    {τ z t:ℂ}(uτ:‖τ‖=1){k:ℕ}(hk:0<k)
    (H:regular Y t)(J:regular Y (t*Y 1*Y 2))
    (T:τ^3*(Y 0*Y 1)^k*t^k=1)
    (E:τ*z^k*squareFlavorK Y*matter Y t=1)
    (F:(z/t)^k*((matter Y t)^2*matter Y (t*Y 1*Y 2))=1):
    τ^4*(Y 0*Y 1)^(2*k)=1:=by
  have V:=congrArg norm T
  simp only [norm_mul,norm_pow,uτ,U,one_pow,one_mul,norm_one] at V
  have ut:‖t‖=1:=by
    rcases lt_trichotomy ‖t‖ 1 with L|L|L
    · have C:=pow_lt_pow_left₀ L (norm_nonneg t) hk.ne'
      rw [V,one_pow] at C;exact (lt_irrefl 1 C).elim
    · exact L
    · have C:=pow_lt_pow_left₀ L zero_le_one hk.ne'
      rw [V,one_pow] at C;exact (lt_irrefl 1 C).elim
  have nt:t≠0:=by intro Z;rw [Z,norm_zero] at ut;exact zero_ne_one ut
  have Eq:=repeated_upper_square_eliminate_scale nt E F
  have us:‖t*Y 1*Y 2‖=1:=by rw [norm_mul,norm_mul,ut,U,U,one_mul,one_mul]
  have A:=actual_unit_matter_conj U R.balanced ut H
  have B:=actual_unit_matter_conj U R.balanced us J
  have K:=squareFlavorK_unit_conj U R
  have C:conj (matter Y t*matter Y (t*Y 1*Y 2))=matter Y t*matter Y (t*Y 1*Y 2):=by
    rw [map_mul,A,B]
  have P:=real_product_phase (squareFlavorK_nonzero R) (one_ne_zero: (1:ℂ)≠0)
    K (map_one _) C (show (τ*t^k)*squareFlavorK Y*1=matter Y t*matter Y (t*Y 1*Y 2) by rw [mul_one,←Eq])
  have up:‖τ*t^k‖=1:=by rw [norm_mul,norm_pow,uτ,ut,one_pow,one_mul]
  have S:=unit_real_phase_square up P
  have Z:τ^2*(Y 0*Y 1)^k*(τ*t^k)=1:=by linear_combination T
  have V:=congrArg (fun x:ℂ=>x^2) Z
  rw [one_pow,mul_pow,mul_pow,S,mul_one,←pow_mul,←pow_mul,Nat.mul_comm k 2] at V
  exact V

theorem repeated_upper_generic_phase_impossible
    {Y:Flavors}(U:∀a,‖Y a‖=1)(R:SquareFlavorRegular Y)(M:BalancedMonomialOnly Y)
    {τ z t:ℂ}{k s:ℕ}(hk:0<k)(hs:0<s)(Tτ:τ^s=1)
    (H:regular Y t)(J:regular Y (t*Y 1*Y 2))
    (T:τ^3*(Y 0*Y 1)^k*t^k=1)
    (E:τ*z^k*squareFlavorK Y*matter Y t=1)
    (F:(z/t)^k*((matter Y t)^2*matter Y (t*Y 1*Y 2))=1):False:=by
  have V:=congrArg norm Tτ
  rw [norm_pow,norm_one] at V
  have uτ:‖τ‖=1:=by
    rcases lt_trichotomy ‖τ‖ 1 with L|L|L
    · have C:=pow_lt_pow_left₀ L (norm_nonneg τ) hs.ne'
      rw [V,one_pow] at C;exact (lt_irrefl 1 C).elim
    · exact L
    · have C:=pow_lt_pow_left₀ L zero_le_one hs.ne'
      rw [V,one_pow] at C;exact (lt_irrefl 1 C).elim
  have D:=repeated_upper_phase_forces_resonance U R uτ hk H J T E F
  have D':(Y 0*Y 1)^(2*k*s)=1:=by
    have W:=congrArg (fun x:ℂ=>x^s) D
    rw [one_pow,mul_pow,←pow_mul (τ),Nat.mul_comm 4 s,pow_mul,Tτ,one_pow,one_mul,←pow_mul] at W
    exact W
  exact generic_denominator_power_product_ne_one M (m:=1) (n:=1) (by decide)
    (Nat.mul_pos (Nat.mul_pos (show 0<2 by decide) hk) hs) (by simpa using D')

#print axioms repeated_upper_phase_forces_resonance
#print axioms repeated_upper_generic_phase_impossible
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
