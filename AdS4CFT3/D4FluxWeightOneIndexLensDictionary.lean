import AdS4CFT3.D4FluxSignedChiralRankThreshold
import AdS4CFT3.D4FluxFiniteRankVacuumLensAlgebra
import AdS4CFT3.D4FluxLevelOneRankStableWeightOne
import AdS4CFT3.D4FluxLevelOneWeightOneSingleBrane

/-! # The complete ordinary-index weight-one coefficient matches the angular vacuum ring

Two independently defined quantities meet: (1) the signed sum of
all finite-rank monopole localization integrals at physical
weight one; (2) the dimension of the degree-two conventional
chiral polynomial functions on Symᴺ(S⁷/ℤₖ), using mixed
Aᵢ=zᵢ and Bⱼ=bar z_{j+2} polarizations. The equality holds at
every positive level and every nonzero finite rank, including
the finite-N loss of a second copy at N=1, k=1. It is an identity
of **these graded coefficients**, not an isomorphism between the
full index (which includes negative fermion contributions) and
the holomorphic Hilbert series, nor a full SCFT-to-bulk OPE map. -/
noncomputable section
namespace AdS4CFT3.D4FluxWeightOneIndexLensDictionary
open ABJM.Hilbert
open D4FluxSignedChiralRankThreshold (count minimum all_ranks)
open D4FluxCompleteIndexFiniteSum (full)
def unrestricted (n d:ℕ):ChiralPatterns n 1 d≃Patterns n 1 d where
  toFun:=Subtype.val
  invFun a:=⟨a,fun _ _=>by simp⟩
  left_inv _:=rfl
  right_inv _:=rfl
theorem unit_polarizations (n d:ℕ):count n 1 d=Module.finrank ℂ (LinearMap.range (vacuumFunctions n 1 d)) := by
  unfold count;rw [signed_finiteN_hilbert,finiteN_vacuum_function_count];exact Fintype.card_congr (unrestricted n d)
def expectation (n k:ℕ):ℕ:=if k=1 then (if n=1 then 10 else 20) else if k=2 then 10 else 4
theorem angular_count (n k:ℕ) [NeZero k] (N:0<n):count n k 2=expectation n k := by
  by_cases K:k=1
  · subst k;by_cases Q:n=1
    · subst n;unfold count;rw [rank_one_chiral_quadratics];norm_num [expectation]
    · rw [unit_polarizations,show 2=2*1 by decide,second_holomorphic_level (k:=1) (by omega)]
      norm_num [expectation,Q,Nat.choose]
  · have H:count 1 k 2=count n k 2:=all_ranks (n:=1) N (by simp [minimum,K])
    rw [←H];unfold count;rw [rank_one_chiral_quadratics]
    simp [expectation,K]
theorem physical_count (n k:ℕ) [NeZero k] (N:0<n):full n k 2 1 1=(expectation n k:ℂ) := by
  by_cases K:k=1
  · subst k;by_cases Q:n=1
    · subst n;simpa [expectation] using D4FluxLevelOneWeightOneSingleBrane.unrefined
    · obtain ⟨t,E⟩:=Nat.exists_eq_add_of_le (by omega:2≤n);rw [E]
      simpa [expectation,show 2+t≠1 by omega] using D4FluxLevelOneRankStableWeightOne.unrefined t
  · obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero N.ne';by_cases L:k=2
    · subst k;simpa [expectation] using D4FluxCompleteIndexWeightOne.unrefined_two m
    · have H:2<k:=by have q:=NeZero.pos k;omega
      simpa [expectation,K,L] using D4FluxCompleteIndexWeightOne.unrefined_above m k H
theorem dictionary (n k:ℕ) [NeZero k] (N:0<n):full n k 2 1 1=(count n k 2:ℂ) := by rw [angular_count n k N,physical_count n k N]
theorem actual_lens (n k:ℕ) [NeZero k] (N:0<n):
    full n k 2 1 1=(Module.finrank ℂ (LinearMap.range (D4FluxFiniteRankVacuumLensAlgebra.restriction n k 2)):ℂ) := by
  rw [dictionary n k N,D4FluxSignedChiralRankThreshold.count,LinearMap.finrank_range_of_inj (chiralVacuum_injective n k 2),
    LinearMap.finrank_range_of_inj (D4FluxFiniteRankVacuumLensAlgebra.graded_faithful n k 2)]
end AdS4CFT3.D4FluxWeightOneIndexLensDictionary
#print axioms AdS4CFT3.D4FluxWeightOneIndexLensDictionary.actual_lens
