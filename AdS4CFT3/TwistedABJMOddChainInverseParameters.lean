import AdS4CFT3.TwistedABJMOddChainSeed
/-! The odd-chain nonresonance conditions are stable under the actual
inverse-fugacity, inverse-topological mirror. This supplies the
same-parameter right-excess construction without a new assumption. -/
noncomputable section
namespace AdS4CFT3.Twisted.CyclicSector.Star.OddChain
open Complex

theorem mirror_ratio_nonTorsion {a b:ℂ}(NT:∀n:ℤ,(a/b)^n=1→n=0):
    ∀n:ℤ,(a⁻¹/b⁻¹)^n=1→n=0:=by
  intro n E
  rw [inv_div_inv,←inv_div,inv_zpow] at E
  exact NT n (inv_inj.mp (by simpa only [inv_one] using E))

theorem mirror_finite_rank_nonresonance {m k:ℕ}{a b τ:ℂ}
    (NR:∀d:ℕ,0<d→d≤m+1→∀p:ℤ,τ^d*b^(k*d)*(a/b)^(p*(k:ℤ))≠1):
    ∀d:ℕ,0<d→d≤m+1→∀p:ℤ,(τ⁻¹)^d*(b⁻¹)^(k*d)*(a⁻¹/b⁻¹)^(p*(k:ℤ))≠1:=by
  intro d hd hm p E
  apply NR d hd hm p
  rw [inv_div_inv,←inv_div,inv_zpow,inv_pow,inv_pow,←mul_inv,←mul_inv] at E
  exact inv_inj.mp (by simpa only [inv_one] using E)

#print axioms mirror_finite_rank_nonresonance
end AdS4CFT3.Twisted.CyclicSector.Star.OddChain

