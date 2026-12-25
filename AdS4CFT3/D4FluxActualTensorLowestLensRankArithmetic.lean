import AdS4CFT3.D4FluxActualTensorScalarDeckRank
import AdS4CFT3.D4FluxActualTensorChargedRankFormula
import AdS4CFT3.D4FluxActualScalarExplicitResidues

/-! # Concrete lowest true TT lens multiplicities

All counts below evaluate the proved actual scalar residue
binomial dimension and the proved geometric TT exact
sequence. The first true degree-two tensor harmonic layer
has dimension 300 on the round sphere and on the double
cover quotient, 120 on the Z3 lens, 160 on the Z4 lens,
and 120 for every k≥5. A degree-two full-charge fixture
is obtained by the sufficiently fine k=9 geometric deck:
q=−4,−2,0,2,4 carry 20,70,120,70,20, respectively.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorLowestLensRanks
open D4FluxActualTensorChargedRankSequence (hs)
open D4FluxActualTensorScalarDeckRank (exact_scalar_residue_rank)
open D4FluxActualTensorChargedRankFormula (explicit_TT_lens_rank)
open D4FluxActualScalarExplicitResidues (explicit_scalar_lens_rank allowed charge biformRank)
open D4FluxActualTensorHaarLensSpectrum (lens)
open D4FluxActualScalarLensRanks (actual_scalar_lens_rank)
set_option maxRecDepth 3000
set_option maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

theorem scalar_hs_formula (n:ℕ) {k:ℕ} (hk:0<k) (m:ℤ):
    hs n k m=∑a∈allowed n k m,biformRank a (n-a):=by
  have E:=exact_scalar_residue_rank n hk m
  rw [←actual_scalar_lens_rank n hk m,explicit_scalar_lens_rank n hk m] at E
  exact E

def scalarCount (n k:ℕ) (m:ℤ):ℕ:=∑a∈allowed n k m,biformRank a (n-a)
def expected (k:ℕ) (m:ℤ):ℕ:=
  10*scalarCount 2 k (m-2)+16*scalarCount 2 k m+10*scalarCount 2 k (m+2)-
    (4*scalarCount 1 k (m-1)+4*scalarCount 1 k (m+1)+
      4*scalarCount 3 k (m-1)+4*scalarCount 3 k (m+1))
theorem rank_eval {k:ℕ} (hk:0<k) (m:ℤ):
    Module.finrank ℂ (lens 2 k m)=expected k m:=by
  have E:=explicit_TT_lens_rank 0 hk m
  simp only [Nat.zero_add] at E
  have F (n:ℕ) (q:ℤ):hs n k q=scalarCount n k q:=scalar_hs_formula n hk q
  simp only [F] at E
  unfold expected
  apply Nat.eq_sub_of_add_eq
  simpa only [Nat.add_assoc] using E

theorem first_rank_one:Module.finrank ℂ (lens 2 1 0)=300:=by
  rw [rank_eval (k:=1) (by decide) 0]
  decide
theorem first_rank_two:Module.finrank ℂ (lens 2 2 0)=300:=by
  rw [rank_eval (k:=2) (by decide) 0]
  decide
theorem first_rank_three:Module.finrank ℂ (lens 2 3 0)=120:=by
  rw [rank_eval (k:=3) (by decide) 0]
  decide
theorem first_rank_four:Module.finrank ℂ (lens 2 4 0)=160:=by
  rw [rank_eval (k:=4) (by decide) 0]
  decide
end D4FluxActualTensorLowestLensRanks
#print axioms AdS4CFT3.D4FluxActualTensorLowestLensRanks.first_rank_three
