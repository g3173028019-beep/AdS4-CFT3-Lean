import AdS4CFT3.D4FluxActualTraceKernelPresentation
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-! # Exact first finite-N relation at positive holomorphic charge N+1

Every positive level-k trace letter costs at least k matter
units. Thus universal trace polynomials of weighted degree at
most kN have trace number at most N and the actual trace map
is injective on that whole subspace. Conversely the (N+1)-row
collision polynomial built from a single degree-k row is
nonzero, actual trace image zero, and genuinely homogeneous of
matter degree k(N+1). This locates the first finite-rank trace
relation in the classical positive holomorphic operator
algebra exactly, and connects the previously checked stable
multiplicity to actual independent low-energy trace operators.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualFirstFiniteRankTraceRelation
open MvPolynomial
open D4FluxActualUniversalTraceCollisionRelations
open D4FluxActualTraceNormalFormIndependence (low_degree_nonzero)
open D4FluxActualMultiflavorResidualRing (weight)
open D4FluxActualVeroneseBraneLetters (weight_add)
open D4FluxActualMultiflavorDistinctTraces (merged_total total_weight)
def matter {k:ℕ} (r:Letter k):ℕ:=weight r.val
theorem matter_ge_level {k:ℕ} (r:Letter k):k≤matter r:=by
  obtain ⟨m,H⟩:=r.property.1
  have A:=r.property.2
  rw [H] at A
  have M:1≤m:=by
    by_contra! E
    have Z:m=0:=by omega
    rw [Z,mul_zero] at A
    omega
  change k≤weight r.val
  rw [H]
  simpa using Nat.mul_le_mul_left k M
theorem matter_length_bound {k:ℕ} (d:Letter k→₀ℕ):
    k*(d.sum (fun _ n=>n))≤Finsupp.weight matter d:=by
  rw [Finsupp.weight_apply,Finsupp.sum,Finsupp.sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r _
  change k*d r≤d r*matter r
  rw [mul_comm k (d r)]
  exact Nat.mul_le_mul_left _ (matter_ge_level r)
def MatterBound {k:ℕ} (B:ℕ) (F:Formal k):Prop:=
  ∀d∈F.support,Finsupp.weight matter d≤B
theorem trace_degree_bound (N k:ℕ) (hk:0<k) (F:Formal k) (H:MatterBound (k*N) F):
    F.totalDegree≤N:=by
  rw [totalDegree]
  apply Finset.sup_le
  intro d hd
  exact Nat.le_of_mul_le_mul_left ((matter_length_bound d).trans (H d hd)) hk
theorem stable_weight_injective (N k:ℕ) (hk:0<k) (F:Formal k) (H:MatterBound (k*N) F):
    traceMap N k F=0→F=0:=by
  intro h
  by_contra Z
  exact low_degree_nonzero F (trace_degree_bound N k hk F H) Z h
theorem no_homogeneous_relation (N k D:ℕ) (hk:0<k) (HD:D≤k*N)
    (F:Formal k) (hf:F.IsWeightedHomogeneous matter D) (H:traceMap N k F=0):F=0:=by
  apply stable_weight_injective N k hk F _ H
  intro d hd
  exact (hf (mem_support_iff.mp hd)).trans_le HD
def wordWeight {k m:ℕ} (v:Fin m→Letter k):ℕ:=∑j:Fin m,matter (v j)
theorem merged_weight {k m:ℕ} (r:Letter k) (v:Fin m→Letter k) (j:Fin m):
    wordWeight (merged r v j)=matter r+wordWeight v:=by
  change (∑i:Fin m,weight ((merged r v j i).val))=weight r.val+∑i:Fin m,weight (v i).val
  rw [←total_weight,merged_val,merged_total,weight_add,total_weight]
theorem collision_weighted_homogeneous (k m:ℕ) (v:Fin m→Letter k):
    (distinctFormal m v).IsWeightedHomogeneous matter (wordWeight v):=by
  induction m with
  | zero=>simp [distinctFormal,wordWeight,isWeightedHomogeneous_one]
  | succ m IH=>
    let r:=v 0
    let t:Fin m→Letter k:=fun i=>v i.succ
    have W:wordWeight v=matter r+wordWeight t:=by
      rw [wordWeight,Fin.sum_univ_succ];rfl
    rw [distinctFormal,W]
    have A:(X r*distinctFormal m t).IsWeightedHomogeneous matter (matter r+wordWeight t):=
      (isWeightedHomogeneous_X ℂ matter r).mul (IH t)
    have B:(∑j:Fin m,distinctFormal m (merged r t j)).IsWeightedHomogeneous matter (matter r+wordWeight t):=by
      change (∑j:Fin m,distinctFormal m (merged r t j))∈weightedHomogeneousSubmodule ℂ matter (matter r+wordWeight t)
      apply Submodule.sum_mem
      intro j _
      rw [mem_weightedHomogeneousSubmodule,←merged_weight r t j]
      exact IH _
    exact Submodule.sub_mem (weightedHomogeneousSubmodule ℂ matter _) A B
def axisLetter (k:ℕ) (hk:0<k):Letter k:=
  ⟨fun a=>if a=0 then k else 0,by
    have E:weight (fun a:Fin 4=>if a=0 then k else 0)=k:=by simp [weight]
    rw [E];exact ⟨dvd_refl k,hk⟩⟩
theorem first_relation (N k:ℕ) (hk:0<k):
    ∃F:Formal k,F≠0 ∧ F.IsWeightedHomogeneous matter (k*(N+1)) ∧ traceMap N k F=0:=by
  let r:=axisLetter k hk
  let v:Fin (N+1)→Letter k:=fun _=>r
  let F:=distinctFormal (N+1) v
  have E:matter r=k:=by simp [r,axisLetter,matter,weight]
  have W:wordWeight v=k*(N+1):=by
    simp [wordWeight,v,E,mul_comm]
  refine ⟨F,?_,?_,?_⟩
  · intro Z
    have T:=leading_remainder k N v
    change (F-topWord v).totalDegree≤N at T
    rw [Z,zero_sub,totalDegree_neg] at T
    have V:topWord v=X r^(N+1):=by simp [topWord,v,Finset.prod_const]
    rw [V,totalDegree_X_pow] at T
    omega
  · rw [←W]
    exact collision_weighted_homogeneous k _ v
  · exact RingHom.mem_ker.mp (relation_ideal_member N k v)
end AdS4CFT3.D4FluxActualFirstFiniteRankTraceRelation
#print axioms AdS4CFT3.D4FluxActualFirstFiniteRankTraceRelation.no_homogeneous_relation
#print axioms AdS4CFT3.D4FluxActualFirstFiniteRankTraceRelation.first_relation
