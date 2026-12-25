import AdS4CFT3.D4FluxActualBalancedWeylCoefficientBasis

/-! # Actual finite-rank four-flavor protected fixed-charge dimensions

The actual protected Cartan polynomial space with degree p on each
of n equal-flux rows is linearly equivalent to functions on unordered
n-element multisets of four-component degree-p monomials. Consequently
its dimension is the symmetric-power dimension of the true four-flavor
letter alphabet, binomial(binomial(p+3,3)+n-1,n). The formula is exact
including charge zero and coincident rows, and is derived from the
actual polynomial coefficient space rather than imposed on it.
The assignment p=k*m is the standard diagonal Gauss-law input.

No assertion of quantum nonrenormalization or arbitrary off-diagonal
oscillator spectrum is required for this classical protected sector. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualMultiflavorFixedChargeMultiplicity
open D4FluxActualBalancedWeylCoefficientBasis (sector Bag exactCoefficientEquiv)
open D4FluxActualMultiflavorGeneratorCount (row_shell_count)
open D4FluxActualVeroneseBraneLetters (degreeKRows)
theorem actual_fixed_charge_rank (n p:ℕ):
    Module.finrank ℂ (sector n p)=((p+3).choose 3+n-1).choose n:=by
  classical
  rw [(exactCoefficientEquiv n p).finrank_eq]
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_self,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  change Fintype.card (Sym (degreeKRows p) n)=_
  rw [Sym.card_sym_eq_choose,row_shell_count]
theorem charge_zero (n:ℕ):Module.finrank ℂ (sector n 0)=1:=by
  rw [actual_fixed_charge_rank]
  simp
theorem rank_zero (p:ℕ):Module.finrank ℂ (sector 0 p)=1:=by
  rw [actual_fixed_charge_rank]
  simp
theorem physical_GNO_single_block_count (n k m:ℕ):
    Module.finrank ℂ (sector n (k*m))=(((k*m+3).choose 3)+n-1).choose n:=
  actual_fixed_charge_rank n (k*m)
theorem single_brane (p:ℕ):Module.finrank ℂ (sector 1 p)=(p+3).choose 3:=by
  rw [actual_fixed_charge_rank]
  simp
theorem degree_one_symmetric (n:ℕ):Module.finrank ℂ (sector n 1)=(n+3).choose 3:=by
  rw [actual_fixed_charge_rank]
  change (4+n-1).choose n=_
  rw [show 4+n-1=n+3 by omega]
  exact (Nat.choose_symm (n:=n+3) (k:=n) (by omega)).symm.trans (congrArg ((n+3).choose) (by omega))
theorem small_nontrivial_fixtures:
    Module.finrank ℂ (sector 2 2)=55 ∧
    Module.finrank ℂ (sector 3 2)=220 ∧
    Module.finrank ℂ (sector 2 3)=210 ∧
    Module.finrank ℂ (sector 3 3)=1540:=by
  rw [actual_fixed_charge_rank,actual_fixed_charge_rank,actual_fixed_charge_rank,actual_fixed_charge_rank]
  decide
end AdS4CFT3.D4FluxActualMultiflavorFixedChargeMultiplicity
#print axioms AdS4CFT3.D4FluxActualMultiflavorFixedChargeMultiplicity.actual_fixed_charge_rank
