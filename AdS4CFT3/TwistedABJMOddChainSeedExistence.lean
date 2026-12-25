import AdS4CFT3.TwistedABJMOddChainSeed
/-! # The exact chain seeds do not require additional holonomy input
At every positive Chern-Simons level, algebraic closedness of the
complex torus supplies the common chain origin and the detached root.
This is conditional only on explicit external fugacity resonances.
The construction is uniform in m and includes the physical choice
of every root of the two seed monomial equations. -/
noncomputable section
namespace AdS4CFT3.Twisted.CyclicSector.Star.OddChain
open Complex
variable {m k:ℕ}

theorem choose_chain_seed (a b τ:ℂ)(K:0<k)
    (A:a≠0)(B:b≠0)(T:τ≠0)
    (NT:∀n:ℤ,(a/b)^n=1→n=0)
    (NR:∀d:ℕ,0<d→d≤m+1→∀p:ℤ,τ^d*b^(k*d)*(a/b)^(p*(k:ℤ))≠1):
    ∃D:ChainSeed m k,D.a=a∧D.b=b∧D.τ=τ:=by
  obtain ⟨c,hc⟩:=IsAlgClosed.exists_pow_nat_eq ((τ*b^k)^m) K
  obtain ⟨z,hz⟩:=IsAlgClosed.exists_pow_nat_eq τ⁻¹ K
  have C:c≠0:=by
    intro H
    rw [H,zero_pow K.ne'] at hc
    exact (pow_ne_zero _ (mul_ne_zero T (pow_ne_zero _ B))) hc.symm
  have Z:z≠0:=by
    intro H
    rw [H,zero_pow K.ne'] at hz
    exact (inv_ne_zero T) hz.symm
  have P:τ*z^k=1:=by rw [hz,mul_inv_cancel₀ T]
  exact ⟨⟨a,b,τ,c,z,K,A,B,T,C,Z,NT,NR,hc,P⟩,rfl,rfl,rfl⟩

/-- A convenient verifiable sufficient condition for the full family
of resonances. Fugacities a,b may be positive real radial weights:
their ratio must not have modulus one. Then a non-torsion angular
topological fugacity eliminates every possible positive power. -/
theorem positive_radial_nonresonance (a b:ℝ)(A:0<a)(B:0<b)(D:a≠b)
    (τ:ℂ)(U:‖τ‖=1)(NT:∀d:ℕ,0<d→τ^d≠1):
    (∀n:ℤ,((a:ℂ)/(b:ℂ))^n=1→n=0)∧
    ∀d:ℕ,0<d→∀p:ℤ,τ^d*(b:ℂ)^(k*d)*((a:ℂ)/(b:ℂ))^(p*(k:ℤ))≠1:=by
  have R:0<a/b:=div_pos A B
  have E:a/b≠1:=by intro h;apply D;simpa only [one_mul] using (div_eq_iff B.ne').mp h
  constructor
  · intro n h
    have H:(a/b)^n=1:=by exact_mod_cast h
    have I:StrictMono (fun n:ℤ=>(a/b)^n) ∨ StrictAnti (fun n:ℤ=>(a/b)^n):=by
      rcases lt_or_gt_of_ne E with e|e
      · exact Or.inr (zpow_right_strictAnti₀ R e)
      · exact Or.inl (zpow_right_strictMono₀ e)
    have H':(a/b)^n=(a/b)^(0:ℤ):=by simpa using H
    rcases I with I|I
    · exact I.injective H'
    · exact I.injective H'
  · intro d hd p h
    let x:ℝ:=b^(k*d)*(a/b)^(p*(k:ℤ))
    have X:0<x:=mul_pos (pow_pos B _) (zpow_pos R _)
    have H:τ^d*(x:ℂ)=1:=by
      unfold x
      push_cast
      simpa only [mul_assoc] using h
    have normH:=congrArg norm H
    rw [norm_mul,norm_pow,U,one_pow,one_mul,Complex.norm_real,Real.norm_of_nonneg X.le,norm_one] at normH
    apply NT d hd
    rw [normH,ofReal_one,mul_one] at H
    exact H

#print axioms choose_chain_seed
#print axioms positive_radial_nonresonance
end AdS4CFT3.Twisted.CyclicSector.Star.OddChain

