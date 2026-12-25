import AdS4CFT3.D4FluxActualFirstFiniteRankTraceRelation
import AdS4CFT3.D4FluxActualResidualHilbertSpace

/-! # Exact stable-charge multitrace dictionary as a graded vector space

Actual trace evaluation preserves matter grading when a formal
positive row trace is assigned its true four-flavor row weight.
For any physical homogeneous polynomial choose a universal
trace representative and take its component at the same
matter grade. This is still a representative of the original
polynomial, because evaluation commutes with homogeneous
projection. At D≤kN the first-relation theorem gives uniqueness.
Thus the actual finite-N ring at every stable matter grade
is linearly isomorphic to the space of freely generated trace
monomials with the true single-particle weights, not just
equal in dimension to a bosonic Hilbert series. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualStableWeightedTraceDictionary
open MvPolynomial
open D4FluxActualDressedAlternantPieri (Polys)
open D4FluxActualMultiflavorResidualRing (Row weight rowExponent rowExponent_entry rowMonomial trace physicalRing)
open D4FluxActualUniversalTraceCollisionRelations (Letter Formal traceMap)
open D4FluxActualFirstFiniteRankTraceRelation (matter no_homogeneous_relation)
open D4FluxActualTraceKernelPresentation (exact_range)
open D4FluxActualResidualHilbertSpace (sector)
variable {N k:ℕ}
theorem actual_row_degree (i:Fin N) (r:Row):(rowExponent i r).degree=weight r:=by
  rw [Finsupp.degree_eq_sum,Fintype.sum_prod_type]
  simp only [rowExponent_entry,weight]
  rw [Finset.sum_comm]
  simp
theorem trace_hom (r:Letter k):(trace (N:=N) r.val).IsHomogeneous (matter r):=by
  apply IsHomogeneous.sum
  intro i _
  exact isHomogeneous_monomial _ (actual_row_degree i r.val)
theorem trace_monomial_hom (d:Letter k→₀ℕ) (c:ℂ):
    (traceMap N k (monomial d c)).IsHomogeneous (Finsupp.weight matter d):=by
  rw [traceMap,aeval_monomial,algebraMap_eq]
  apply IsHomogeneous.C_mul
  rw [Finsupp.weight_apply,Finsupp.sum,Finsupp.prod]
  apply IsHomogeneous.prod
  intro r _
  simpa [nsmul_eq_mul,mul_comm] using (trace_hom (N:=N) r).pow (d r)
theorem trace_weighted_hom {F:Formal k} {D:ℕ} (H:F.IsWeightedHomogeneous matter D):
    (traceMap N k F).IsHomogeneous D:=by
  rw [←F.support_sum_monomial_coeff,map_sum]
  apply IsHomogeneous.sum
  intro e he
  rw [←H (mem_support_iff.mp he)]
  exact trace_monomial_hom e _
theorem trace_component (F:Formal k) (D:ℕ):
    traceMap N k (weightedHomogeneousComponent matter D F)=homogeneousComponent D (traceMap N k F):=by
  classical
  rw [weightedHomogeneousComponent_apply,map_sum]
  conv_rhs => rw [←F.support_sum_monomial_coeff,map_sum,map_sum]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  rw [homogeneousComponent_of_mem (trace_monomial_hom (N:=N) d (F.coeff d))]
  by_cases H:Finsupp.weight matter d=D <;>simp [H,Ne.symm]
def weightedSector (k D:ℕ):Submodule ℂ (Formal k):=weightedHomogeneousSubmodule ℂ matter D
def stableMap (N k D:ℕ) [NeZero k]:weightedSector k D→ₗ[ℂ]sector N k D where
  toFun F:=⟨traceMap N k F.val,by
    have E:traceMap N k F.val∈physicalRing N k:=by
      rw [←exact_range N k]
      exact AlgHom.mem_range_self _ _
    exact ⟨E,trace_weighted_hom F.property⟩⟩
  map_add' F G:=Subtype.ext (map_add _ _ _)
  map_smul' a F:=Subtype.ext (map_smul _ _ _)
theorem stableMap_surjective (N k D:ℕ) [NeZero k]:
    Function.Surjective (stableMap N k D):=by
  intro F
  have H:F.val∈physicalRing N k:=F.property.1
  rw [←exact_range N k] at H
  obtain ⟨G,E⟩:=H
  change traceMap N k G=F.val at E
  refine ⟨⟨weightedHomogeneousComponent matter D G,weightedHomogeneousComponent_isWeightedHomogeneous D G⟩,Subtype.ext ?_⟩
  change traceMap N k (weightedHomogeneousComponent matter D G)=F.val
  rw [trace_component,E]
  exact homogeneousComponent_eq_self F.property.2
theorem stableMap_injective (N k D:ℕ) [NeZero k] (H:D≤k*N):
    Function.Injective (stableMap N k D):=by
  intro F G E
  have H₁:traceMap N k F.val=traceMap N k G.val:=congrArg Subtype.val E
  have E₁:(F.val-G.val).IsWeightedHomogeneous matter D:=(weightedSector k D).sub_mem F.property G.property
  have E₂:traceMap N k (F.val-G.val)=0:=by rw [map_sub,H₁,sub_self]
  have Z:=no_homogeneous_relation N k D (Nat.pos_of_ne_zero (NeZero.ne k)) H _ E₁ E₂
  exact Subtype.ext (sub_eq_zero.mp Z)
def actual_stable_trace_equiv (N k D:ℕ) [NeZero k] (H:D≤k*N):
    weightedSector k D≃ₗ[ℂ]sector N k D:=
  LinearEquiv.ofBijective (stableMap N k D) ⟨stableMap_injective N k D H,stableMap_surjective N k D⟩
end AdS4CFT3.D4FluxActualStableWeightedTraceDictionary
#print axioms AdS4CFT3.D4FluxActualStableWeightedTraceDictionary.actual_stable_trace_equiv
