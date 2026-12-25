import AdS4CFT3.D4FluxActualSixFermionHaarLensCount

/-! # Small physical lens-spectrum regression of the actual all-k count

The newly verified all-residue physical Haar rank formula
has independently established round and central checks.
Evaluate its genuine low-level coefficient multiplicities
for these and the first noncentral quotients. In particular
the exceptional k=4 alternate spin lift has the same total
ground count as standard k=4, but different massless RS and
trace multiplicities. The k=3 first excited level is nonzero
even though the standard k=2 and k=4 projections remove the
entire odd common level. These are actual finite physical
angular counts with the standard external polarizations.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualSixFermionHaarLensRegression
open D4FluxActualSixFermionHaarLensCount (ordinaryRank ordinary_exact physicalLensFermion exact_six_physical_lens_count exactMultiplicity)
open D4FluxActualMonogenicDeckFischerRank (monogenicMultiplicity)
open D4FluxActualTransverseDeckTangencyRank (transverseMultiplicity)
open D4FluxActualFermionLevelArithmetic (polarRS)
set_option maxHeartbeats 200000
set_option maxRecDepth 20000

theorem ground_one:physicalLensFermion false 0 1 (by decide) 0=128:=by
  rw [exact_six_physical_lens_count]
  have A:monogenicMultiplicity 1 0 0 false=8:=by decide
  have B:monogenicMultiplicity 1 0 1 true=56:=by decide
  norm_num [exactMultiplicity,polarRS,A,B]
theorem ground_two:physicalLensFermion false 0 2 (by decide) 0=128:=by
  rw [exact_six_physical_lens_count]
  have A:monogenicMultiplicity 2 0 0 false=8:=by decide
  have B:monogenicMultiplicity 2 0 1 true=56:=by decide
  norm_num [exactMultiplicity,polarRS,A,B]
theorem ground_three:physicalLensFermion false 0 3 (by decide) 0=64:=by
  rw [exact_six_physical_lens_count]
  have A:monogenicMultiplicity 3 0 0 false=6:=by decide
  have B:monogenicMultiplicity 3 0 1 true=26:=by decide
  norm_num [exactMultiplicity,polarRS,A,B]
theorem ground_four:physicalLensFermion false 0 4 (by decide) 0=64:=by
  rw [exact_six_physical_lens_count]
  have A:monogenicMultiplicity 4 0 0 false=6:=by decide
  have B:monogenicMultiplicity 4 0 1 true=26:=by decide
  norm_num [exactMultiplicity,polarRS,A,B]
theorem alternate_four:physicalLensFermion false 0 4 (by decide) 2=64:=by
  rw [exact_six_physical_lens_count]
  have A:monogenicMultiplicity 4 2 0 false=2:=by decide
  have B:monogenicMultiplicity 4 2 1 true=30:=by decide
  norm_num [exactMultiplicity,polarRS,A,B]
theorem alternate_four_different_ground:
    ordinaryRank false 0 4 0 false=6∧ordinaryRank false 1 4 0 true=26∧
    ordinaryRank false 0 4 2 false=2∧ordinaryRank false 1 4 2 true=30:=by
  simp only [ordinary_exact false _ 4 (by decide) _,Bool.false_eq_true,if_true,if_false]
  decide

theorem first_three:physicalLensFermion false 1 3 (by decide) 0=256:=by
  rw [exact_six_physical_lens_count]
  have A:monogenicMultiplicity 3 0 1 false=8:=by decide
  have B:monogenicMultiplicity 3 0 0 true=0:=by decide
  have C:monogenicMultiplicity 3 0 2 true=72:=by decide
  have D:transverseMultiplicity true 1 3 0=40:=by decide
  norm_num [exactMultiplicity,polarRS,A,B,C,D]
theorem first_four:physicalLensFermion false 1 4 (by decide) 0=0:=by
  rw [exact_six_physical_lens_count]
  have A:monogenicMultiplicity 4 0 1 false=0:=by decide
  have B:monogenicMultiplicity 4 0 0 true=0:=by decide
  have C:monogenicMultiplicity 4 0 2 true=0:=by decide
  have D:transverseMultiplicity true 1 4 0=0:=by decide
  norm_num [exactMultiplicity,polarRS,A,B,C,D]
end D4FluxActualSixFermionHaarLensRegression
#print axioms AdS4CFT3.D4FluxActualSixFermionHaarLensRegression.first_three
#print axioms AdS4CFT3.D4FluxActualSixFermionHaarLensRegression.alternate_four_different_ground
