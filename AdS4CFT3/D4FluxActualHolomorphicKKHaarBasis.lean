import AdS4CFT3.D4FluxActualHolomorphicKKExtremalBasis
/-! # Faithful actual Haar restriction of the extremal holomorphic basis

The already proved extremal homogeneous harmonic basis is transported
to the genuine untwisted lens Haar layer exactly when k divides n.
The map is the actual harmonic restriction, not a formal label
replacement. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualHolomorphicKKHaarBasis
open D4FluxActualHolomorphicKKExtremalBasis
open D4FluxActualChargedHarmonicRank (harmon)
open D4FluxActualScalarLensRanks (source sourceRep sourceRep_inj)
open D4FluxActualScalarWeakLensTower (lens)
open D4FluxActualFiniteChargeSubspaceDecomposition (deck_mem)
open D4FluxActualFormCircleCharacter (circle_charged angle phase_zero_charge deck_phase_iff)
open D4FluxActualScalarNullBidegreeCount (actual_bidegree_rank)
open D4FluxActualVeroneseBraneLetters (degreeKRows)
set_option backward.isDefEq.respectTransparency false

def deckInclude (n k:ℕ) (hk:0<k) (H:k∣n):harmon n 0 n→ₗ[ℂ]source n k 0 where
  toFun T:=⟨T.val,(deck_mem _ _ _ _).mpr ⟨T.property.1,by
    rw [circle_charged _ T.property.2]
    have E₀:(k:ℤ)∣(n:ℤ):=by exact_mod_cast H
    have E:(k:ℤ)∣(n:ℤ)-(0:ℤ):=by rwa [sub_zero]
    rw [(deck_phase_iff hk _ _).mpr E]⟩⟩
  map_add' T U:=Subtype.ext rfl
  map_smul' a T:=Subtype.ext rfl
def physicalExtremal (n k:ℕ) (hk:0<k) (H:k∣n):harmon n 0 n→ₗ[ℂ]lens n k 0:=
  (sourceRep n k 0).comp (deckInclude n k hk H)

theorem physicalExtremal_inj (n k:ℕ) (hk:0<k) (H:k∣n):
    Function.Injective (physicalExtremal n k hk H):=by
  intro T U E
  change sourceRep n k 0 (deckInclude n k hk H T)=sourceRep n k 0 (deckInclude n k hk H U) at E
  have L:deckInclude n k hk H T=deckInclude n k hk H U:=(sourceRep_inj n k 0) E
  apply Subtype.ext
  exact congrArg (fun x:source n k 0=>x.val) L
def physicalBasis (n k:ℕ) (hk:0<k) (H:k∣n) (r:degreeKRows n):lens n k 0:=
  physicalExtremal n k hk H ⟨basisForm n r,basis_mem n r⟩
theorem physicalBasis_span (n k:ℕ) (hk:0<k) (H:k∣n):
    Submodule.span ℂ (Set.range (physicalBasis n k hk H))=
      LinearMap.range (physicalExtremal n k hk H):=by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨r,rfl⟩
    exact ⟨_,rfl⟩
  · rintro _ ⟨T,rfl⟩
    obtain ⟨a,E⟩:=complete_packet n T
    apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
    refine ⟨a,?_⟩
    have L:∑r:degreeKRows n,a r • (⟨basisForm n r,basis_mem n r⟩:harmon n 0 n)=T:=by
      apply Subtype.ext
      simpa [Submodule.coe_sum] using E
    change (∑r:degreeKRows n,a r • physicalExtremal n k hk H (⟨basisForm n r,basis_mem n r⟩:harmon n 0 n))=_
    simp_rw [←map_smul]
    rw [←map_sum,L]
theorem actual_extremal_lens_rank (n k:ℕ) (hk:0<k) (H:k∣n):
    Module.finrank ℂ (LinearMap.range (physicalExtremal n k hk H))=(n+3).choose 3:=by
  rw [LinearMap.finrank_range_of_inj (physicalExtremal_inj n k hk H)]
  have E:=actual_bidegree_rank n 0
  simp only [Nat.add_zero] at E
  have Q:(n:ℤ)-(0:ℤ)=n:=sub_zero _
  rw [Q] at E
  rw [E]
  norm_num
end AdS4CFT3.D4FluxActualHolomorphicKKHaarBasis
#print axioms AdS4CFT3.D4FluxActualHolomorphicKKHaarBasis.physicalBasis_span
#print axioms AdS4CFT3.D4FluxActualHolomorphicKKHaarBasis.actual_extremal_lens_rank
