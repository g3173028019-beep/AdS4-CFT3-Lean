import AdS4CFT3.D4FluxHalfBPSRadiusTransitions
import AdS4CFT3.D4FluxHalfBPSManyParticleNorm

/-! # Slater contraction for the physical size of a protected M2 radial state

Insert ∑ rᵢ² in a normalized antisymmetric radial orbital. For each
one-body insertion all other positions must match; two permutations
cannot differ at just one site, so only identical determinant terms
survive. The real one-orbital radius has expectation 2n+1. Assembling
and dividing by the independently integrated N-particle norm gives
the collective radius squared N²+2∑mᵢ in the standard unscaled radial
coordinate, valid also at zero excitation. It is not a claim about a
gauge-invariant local primary radius operator of the full SCFT. -/
noncomputable section
namespace AdS4CFT3.D4FluxFiniteRankRadialSize
open D4FluxHalfBPSSlaterSpectrum (sign Perm)
open D4FluxHalfBPSFermiSea (Occupation GNO fill boxes momentum staircase)
open D4FluxHalfBPSLaguerreMeasure (overlap radial)
open D4FluxHalfBPSRadiusTransitions (physical matrix)
def orbital (n m:ℕ) (inserted:Bool):ℝ:=if inserted then physical n m/2 else overlap n m
def one {N:ℕ} (u:Occupation N) (s t:Perm N) (i:Fin N):ℝ:=
  ∏j,orbital (u.val (s j)) (u.val (t j)) (decide (j=i))
def value (n:ℕ):ℝ:=2*(n:ℝ)+1
theorem except_one {N:ℕ} (s t:Perm N) (i:Fin N) (H:∀j,j≠i→s j=t j):
    s=t :=by
  apply Equiv.ext;intro j;by_cases a:j=i
  · subst j;let j:=s.symm (t i)
    have z:s j=t i:=s.apply_symm_apply _
    by_cases h:j=i
    · simpa [h] using z
    · have c:t j=t i:=(H j h).symm.trans z
      exact (h (t.injective c)).elim
  · exact H j a
theorem contraction {N:ℕ} (u:Occupation N) (s t:Perm N) (i:Fin N):
    one u s t i=if s=t then (1/2:ℝ)^N*value (u.val (s i)) else 0 :=by
  classical
  by_cases E:s=t
  · subst t;rw [one,if_pos rfl]
    have loc (j:Fin N):orbital (u.val (s j)) (u.val (s j)) (decide (j=i))=
      (1/2:ℝ)*(if j=i then value (u.val (s i)) else 1):=by
        by_cases J:j=i
        · subst j;simp [orbital,matrix,value];ring
        · simp [J,orbital,radial]
    simp_rw [loc];rw [Finset.prod_mul_distrib];simp
  · rw [one,if_neg E]
    obtain ⟨j,J,T⟩:∃j,j≠i ∧s j≠t j:=by
      by_contra! X;exact E (except_one _ _ _ X)
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [J,orbital,radial,u.property.injective.ne T]
def total {N:ℕ} (u:Occupation N):ℝ:=
  ∑s:Perm N,∑t:Perm N,∑i:Fin N,sign s*sign t*one u s t i
theorem diagonal_shuffle {N:ℕ} (u:Occupation N) (s:Perm N):
    (∑i:Fin N,value (u.val (s i)))=∑i:Fin N,value (u.val i):=by
  simpa using Equiv.sum_comp s (fun j=>value (u.val j))
theorem antisymmetric {N:ℕ} (u:Occupation N):total u=
    (N.factorial:ℝ)*(1/2:ℝ)^N*(∑i,value (u.val i)) :=by
  classical
  unfold total
  have inner (s:Perm N):
      (∑t:Perm N,∑i:Fin N,sign s*sign t*one u s t i)=
        (1/2:ℝ)^N*(∑i:Fin N,value (u.val i)):=by
    rw [Finset.sum_eq_single s]
    · simp only [contraction,ite_true,D4FluxHalfBPSManyParticleNorm.sign_sq,one_mul,
        ←Finset.mul_sum,diagonal_shuffle]
    · intro t _ T;simp [contraction,Ne.symm T]
    · simp
  simp_rw [inner];simp [Fintype.card_perm,mul_assoc]
theorem norm_pos {N:ℕ} (u:Occupation N):0<D4FluxHalfBPSManyParticleNorm.measured u u :=by
  rw [D4FluxHalfBPSManyParticleNorm.norm,if_pos rfl];positivity
theorem expectation {N:ℕ} (u:Occupation N):
    total u/D4FluxHalfBPSManyParticleNorm.measured u u=2*(momentum u:ℝ)+N:=by
  rw [antisymmetric,D4FluxHalfBPSManyParticleNorm.norm,if_pos rfl]
  have p:(N.factorial:ℝ)≠0:=by positivity
  have q:(1/2:ℝ)^N≠0:=by positivity
  simp [value,momentum,Finset.sum_add_distrib,←Finset.mul_sum]
  field_simp [p,q] <;>ring
theorem physical_charge {N:ℕ} (m:GNO N):
    total (fill m)/D4FluxHalfBPSManyParticleNorm.measured (fill m) (fill m)=
       (N:ℝ)^2+2*boxes m :=by
  have S:2*staircase N=N*(N-1):=by
    rw [staircase,Fin.sum_univ_eq_sum_range (fun i:ℕ=>i) N,mul_comm,Finset.sum_range_id_mul_two]
  rcases N with _|d
  · simp [expectation,D4FluxHalfBPSFermiSea.sum_occupied,staircase]
  · have C:=congrArg (fun j:ℕ=>(j:ℝ)) S
    simp only [Nat.succ_sub_one,Nat.cast_mul,Nat.cast_succ,Nat.cast_ofNat] at C
    rw [expectation,D4FluxHalfBPSFermiSea.sum_occupied];push_cast;linear_combination C
end AdS4CFT3.D4FluxFiniteRankRadialSize
#print axioms AdS4CFT3.D4FluxFiniteRankRadialSize.physical_charge
