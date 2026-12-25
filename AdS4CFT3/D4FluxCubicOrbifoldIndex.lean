import AdS4CFT3.D4FluxCubicBosonFermionShell
import AdS4CFT3.D4FluxSignedChiralRankThreshold

/-! # Single-brane ordinary index and the first fermion correction

A finite Fourier average on the actual ℤₖ lens produces the
complete single-brane coefficient at weight 3/2. The symmetric
cube contributes only in magnetic sectors compatible with the
four possible charges −3,−1,+1,+3. The negative single-fermion
states have charges ±1, and therefore survive only at level one.
Thus the weight-one agreement with the vacuum-ring dimension
does not extend to every grade: at N=k=1 the next coefficient
is 16, although the cubic chiral vacuum functions span 20. -/
noncomputable section
namespace AdS4CFT3.D4FluxCubicOrbifoldIndex
open RankOneBF (T ch rootMean mean_character)
open D4FluxCubicBosonFermionShell (q cubicFlavor)
open D4FluxCompleteIndexFiniteSum (full)
open D4FluxSignedChiralRankThreshold (count)
open D4FluxRankTwoGroundCharacter (chi)
theorem difference (k:ℕ) (x:T) (f g:T→ℂ):
    rootMean k x (fun u=>f u-g u)=rootMean k x f-rootMean k x g := by
  simp [rootMean,Finset.sum_sub_distrib,mul_sub]
theorem weight (k:ℕ) [NeZero k] (x:T) (a:ℂ) (p:ℤ):
    rootMean k x (fun u=>a*ch p u)=if (k:ℤ)∣p then a*ch p x else 0 := by
  have E:rootMean k x (fun u=>a*ch p u)=a*rootMean k x (ch p):=by unfold rootMean;rw [←Finset.mul_sum];ring
  rw [E,mean_character];split_ifs <;>simp
theorem spectrum {I:Type*} (k:ℕ) [NeZero k] (x:T) (S:Finset I) (f:I→ℂ) (p:I→ℤ):
    rootMean k x (fun u=>∑i∈S,f i*ch (p i) u)=∑i∈S,if (k:ℤ)∣p i then f i*ch (p i) x else 0 := by
  have E:rootMean k x (fun u=>∑i∈S,f i*ch (p i) u)=∑i∈S,rootMean k x (fun u=>f i*ch (p i) u):=by
    unfold rootMean;rw [Finset.sum_comm,Finset.mul_sum]
  rw [E];simp_rw [weight]
theorem angular (k:ℕ) [NeZero k] (r s:ℂ) (x:T):
    D4FluxAbelianIndexGauss.cyclic 3 k r s x=
      (∑i∈Finset.range 4,if (k:ℤ)∣q i then cubicFlavor r s i*ch (q i) x else 0)-
      (if (k:ℤ)∣1 then (s+s⁻¹)*ch 1 x else 0)-(if (k:ℤ)∣(-1:ℤ) then (r+r⁻¹)*ch (-1) x else 0) := by
  unfold D4FluxAbelianIndexGauss.cyclic;simp_rw [D4FluxCubicBosonFermionShell.signed]
  rw [difference,difference,spectrum,weight,weight]
theorem physical (k:ℕ) [NeZero k] (r s:ℂ):
    full 1 k 3 r s=(∑i∈Finset.range 4,if (k:ℤ)∣q i then cubicFlavor r s i else 0)-
      (if (k:ℤ)∣1 then s+s⁻¹ else 0)-(if (k:ℤ)∣1 then r+r⁻¹ else 0) := by
  rw [D4FluxRankOneFullCyclic.full_at_zero,angular]
  simp only [AddCircle.fourier_eval_zero,mul_one,dvd_neg]
theorem tests (k:ℕ):((k:ℤ)∣1 ↔ k=1) ∧ ((k:ℤ)∣3 ↔k=1 ∨ k=3) := by
  constructor
  · exact_mod_cast (Nat.dvd_one (n:=k))
  · exact_mod_cast Nat.dvd_prime Nat.prime_three
theorem first_negative (k:ℕ) [NeZero k]:
    full 1 k 3 1 1=(if k=1 then 16 else if k=3 then 8 else 0) := by
  rw [physical]
  have A:=tests k
  by_cases E:k=1 <;>by_cases H:k=3 <;>
    norm_num [Finset.sum_range_succ,q,cubicFlavor,D4FluxRankTwoGroundCharacter.dimension,A.1,A.2,E,H]
theorem scalar_count (k:ℕ) [NeZero k]:count 1 k 3=if k=1 then 20 else if k=3 then 8 else 0 := by
  unfold count;rw [ABJM.Hilbert.chiral_rank_one_hilbert]
  have A:=tests k
  by_cases E:k=1 <;>by_cases H:k=3 <;>
    norm_num [Fin.sum_univ_succ,A.1,A.2,E,H]
theorem difference_from_ring (k:ℕ) [NeZero k]:
    full 1 k 3 1 1=(count 1 k 3:ℂ)-(if k=1 then 4 else 0) := by
  rw [first_negative,scalar_count];by_cases E:k=1 <;>by_cases H:k=3 <;>norm_num [E,H]
end AdS4CFT3.D4FluxCubicOrbifoldIndex
#print axioms AdS4CFT3.D4FluxCubicOrbifoldIndex.difference_from_ring
