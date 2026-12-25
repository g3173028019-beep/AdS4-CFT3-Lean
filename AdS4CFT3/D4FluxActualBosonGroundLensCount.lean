import AdS4CFT3.D4FluxActualGroundCurlChargeRanks
import AdS4CFT3.D4FluxActualScalarLensGravitonGround
import AdS4CFT3.D4FluxActualScalarExplicitResidues
import AdS4CFT3.D4FluxActualLowCoexactLensRanks

/-! # The true massless bosonic AdS₄ multiplet on every round lens

The actual first external graviton angular layer is the
constant scalar (rank one). The light coupled gauge field
uses the genuine degree-zero one-form source; the light
trace/six-form scalar is the actual degree-two scalar
harmonic, and the light pseudoscalar uses the genuine
negative-curl degree-zero three-form source. The other
five bosonic branches are absent at common N=0.

The scalar rank follows from the true scalar null bidegree
harmonic count: charge zero has dimension 15 and charges
±2 each dimension 10. Together with actual form lens
ranks, the round and double-cover lenses retain 2+56+35+35
bosonic modes, and every k>2 retains 2+32+15+15=64.
No SO(8) representation branching table is used.
The standard local massless helicity counts of two for
the graviton and each gauge vector are explicit input.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualBosonGroundLensCount
open D4FluxActualScalarWeakLensTower (lens)
open D4FluxActualScalarLensGravitonGround (untwisted_rank)
open D4FluxActualScalarExplicitResidues (explicit_scalar_lens_rank allowed charge biformRank)
open D4FluxActualCoexactLensLayers (quotientLayer)
open D4FluxActualLowCoexactLensRanks (first_one_rank oneform_k_one oneform_k_two oneform_high)
open D4FluxActualDeckSignedRank (lensAngularLayer)
open D4FluxActualGroundCurlChargeRanks (light_ground_large light_ground_round light_ground_central)
set_option backward.isDefEq.respectTransparency false

theorem degree_two_scalar (k:ℕ) (hk:0<k):
    Module.finrank ℂ (lens 2 k 0)=15+(if (k:ℤ)∣2 then 20 else 0):=by
  rw [explicit_scalar_lens_rank 2 hk 0]
  unfold allowed
  rw [Finset.sum_filter]
  have E:Finset.range (2+1)={0,1,2}:=by decide
  rw [E]
  by_cases H:(k:ℤ)∣2
  · have G:(k:ℤ)∣(-2):=dvd_neg.mpr H
    norm_num [charge,biformRank,Nat.choose,H,G]
  · have G:¬(k:ℤ)∣(-2):=fun h=>H (dvd_neg.mp h)
    norm_num [charge,biformRank,Nat.choose,H,G]

theorem degree_two_large {k:ℕ} (hk:2<k):
    Module.finrank ℂ (lens 2 k 0)=15:=by
  rw [degree_two_scalar k (by omega)]
  have H:¬(k:ℤ)∣2:=by
    intro E
    have K:=Int.le_of_dvd (by norm_num:(0:ℤ)<2) E
    omega
  simp [H]
theorem degree_two_round:Module.finrank ℂ (lens 2 1 0)=35:=by
  rw [degree_two_scalar 1 (by decide)];decide
theorem degree_two_central:Module.finrank ℂ (lens 2 2 0)=35:=by
  rw [degree_two_scalar 2 (by decide)];decide

def graviton (k:ℕ):ℕ:=2*Module.finrank ℂ (lens 0 k 0)
def gauge (k:ℕ):ℕ:=2*Module.finrank ℂ (quotientLayer 0 1 k 0)
def lightScalar (k:ℕ):ℕ:=Module.finrank ℂ (lens 2 k 0)
def lightPseudo (k:ℕ):ℕ:=Module.finrank ℂ (lensAngularLayer 0 k false 0)
def groundBoson (k:ℕ):ℕ:=graviton k+gauge k+lightScalar k+lightPseudo k

theorem graviton_count (k:ℕ) (hk:0<k):graviton k=2:=by
  rw [graviton,untwisted_rank k hk 0]
  simp
theorem ground_large {k:ℕ} (hk:2<k):
    graviton k=2 ∧gauge k=32 ∧lightScalar k=15 ∧lightPseudo k=15 ∧groundBoson k=64:=by
  have a:=graviton_count k (by omega)
  have b:gauge k=32:=by rw [gauge,oneform_high k (by omega)]
  have c:lightScalar k=15:=degree_two_large hk
  have d:lightPseudo k=15:=light_ground_large hk
  exact ⟨a,b,c,d,by rw [groundBoson,a,b,c,d]⟩
theorem ground_round:
    graviton 1=2 ∧gauge 1=56 ∧lightScalar 1=35 ∧lightPseudo 1=35 ∧groundBoson 1=128:=by
  have a:=graviton_count 1 (by decide)
  have b:gauge 1=56:=by rw [gauge,oneform_k_one]
  have c:lightScalar 1=35:=degree_two_round
  have d:lightPseudo 1=35:=light_ground_round
  exact ⟨a,b,c,d,by rw [groundBoson,a,b,c,d]⟩
theorem ground_central:
    graviton 2=2 ∧gauge 2=56 ∧lightScalar 2=35 ∧lightPseudo 2=35 ∧groundBoson 2=128:=by
  have a:=graviton_count 2 (by decide)
  have b:gauge 2=56:=by rw [gauge,oneform_k_two]
  have c:lightScalar 2=35:=degree_two_central
  have d:lightPseudo 2=35:=light_ground_central
  exact ⟨a,b,c,d,by rw [groundBoson,a,b,c,d]⟩
end D4FluxActualBosonGroundLensCount
#print axioms AdS4CFT3.D4FluxActualBosonGroundLensCount.ground_large
