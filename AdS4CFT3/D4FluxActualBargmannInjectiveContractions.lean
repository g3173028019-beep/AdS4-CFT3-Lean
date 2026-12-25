import AdS4CFT3.D4FluxActualBargmannTraceWordContractions

/-! # Genuine injective color contractions are exactly matching permutations

An injective assignment of m positive mixed trace letters
occupies precisely m colors. Any equally long word with the
same actual Cartesian exponent must also be injective and
have precisely the same occupied set. There is then a unique
permutation between the two assignments preserving every
letter, with repeated letter types handled automatically.
The true Gaussian squared monomial norm on such an
assignment is the product of the individual row factorials.
These are the finite-rank inputs to the actual planar Wick
factor, not an assumed large-N OPE rule. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualBargmannInjectiveContractions
open MvPolynomial
open D4FluxActualSingleFlavorDressingImage (ActualExponent)
open D4FluxActualMultiflavorResidualRing (Row row rowExponent)
open D4FluxActualUniversalTraceCollisionRelations (Letter)
open D4FluxActualTraceAssignmentLeadingRows
  (assignmentExponent row_assignment occupied occupied_iff full_occupation_iff injected_row)
open D4FluxActualCartesianBargmannMonomials (factorialNorm)
open D4FluxActualBargmannTraceWordContractions (rowFact)
variable {N k m n:ℕ}
theorem matching_range (v:Fin m→Letter k) (w:Fin n→Letter k)
    (f:Fin m→Fin N) (g:Fin n→Fin N) (E:assignmentExponent v f=assignmentExponent w g):
    Set.range f=Set.range g:=by
  ext i
  rw [←occupied_iff v f,←occupied_iff w g,E]
theorem matching_injective {v w:Fin m→Letter k} {f g:Fin m→Fin N}
    (hf:Function.Injective f) (E:assignmentExponent v f=assignmentExponent w g):
      Function.Injective g:=by
  apply (full_occupation_iff w g).mp
  rw [←E]
  exact (full_occupation_iff v f).mpr hf
theorem match_permutation_exists {v w:Fin m→Letter k} {f g:Fin m→Fin N}
    (hf:Function.Injective f) (E:assignmentExponent v f=assignmentExponent w g):
      ∃π:Equiv.Perm (Fin m),g=f∘π∧∀j,w j=v (π j):=by
  have hg:=matching_injective hf E
  have R:=matching_range v w f g E
  have H(j:Fin m):∃i:Fin m,f i=g j:=by
    have T:g j∈Set.range g:=⟨j,rfl⟩
    rw [←R] at T
    exact T
  choose u hu using H
  have I:Function.Injective u:=by
    intro i j G
    apply hg
    rw [←hu i,←hu j,G]
  let π:=Equiv.ofBijective u ⟨I,Finite.injective_iff_surjective.mp I⟩
  have F:g=f∘π:=by funext j;exact (hu j).symm
  refine ⟨π,F,?_⟩
  intro j
  apply Subtype.ext
  calc
    (w j).val=row (assignmentExponent w g) (g j):=(injected_row w g hg j).symm
    _=row (assignmentExponent v f) (f (π j)):=by rw [←E];rw [F];rfl
    _=(v (π j)).val:=injected_row v f hf (π j)
theorem match_permutation_sufficient (v w:Fin m→Letter k) (f:Fin m→Fin N)
    (π:Equiv.Perm (Fin m)) (H:∀j,w j=v (π j)):
      assignmentExponent v f=assignmentExponent w (f∘π):=by
  unfold assignmentExponent
  simp_rw [H,Function.comp_apply]
  exact (Equiv.sum_comp π (fun j=>rowExponent (f j) (v j).val)).symm
def matchingPerms (v w:Fin m→Letter k):Type:={π:Equiv.Perm (Fin m)//∀j,w j=v (π j)}
def matchingAssignments (v w:Fin m→Letter k) (f:Fin m→Fin N):Type:=
  {g:Fin m→Fin N//assignmentExponent v f=assignmentExponent w g}
def actualMatchEquiv (v w:Fin m→Letter k) (f:Fin m→Fin N) (hf:Function.Injective f):
    matchingPerms v w≃matchingAssignments v w f:=by
  let M:matchingPerms v w→matchingAssignments v w f:=fun π=>
    ⟨f∘π.val,match_permutation_sufficient v w f π.val π.property⟩
  apply Equiv.ofBijective M
  constructor
  · intro π σ H
    apply Subtype.ext
    apply Equiv.ext
    intro j
    apply hf
    exact congrArg (fun g:matchingAssignments v w f=>g.val j) H
  · intro g
    obtain ⟨π,E,H⟩:=match_permutation_exists hf g.property
    exact ⟨⟨π,H⟩,Subtype.ext E.symm⟩
theorem injective_factorial (v:Fin m→Letter k) (f:Fin m→Fin N) (hf:Function.Injective f):
    factorialNorm (assignmentExponent v f)=∏j:Fin m,rowFact (v j).val:=by
  classical
  let d:=assignmentExponent v f
  have Z(i:Fin N) (H:i∉Finset.univ.image f):row d i=0:=by
    rw [row_assignment]
    apply Finset.sum_eq_zero
    intro j _
    have E:f j≠i:=fun E=>H (Finset.mem_image.mpr ⟨j,Finset.mem_univ j,E⟩)
    simp [E]
  rw [factorialNorm,Fintype.prod_prod_type]
  change (∏i:Fin N,rowFact (row d i))=_
  rw [←Finset.prod_subset (Finset.subset_univ (Finset.univ.image f))
    (fun i _ H=>show rowFact (row d i)=1 by rw [Z i H];simp [rowFact]),Finset.prod_image]
  · exact Finset.prod_congr rfl (fun j _=>by rw [injected_row v f hf j])
  · intro i _ j _ H
    exact hf H
theorem injective_no_match_longer {v:Fin m→Letter k} {w:Fin n→Letter k}
    {f:Fin m→Fin N} {g:Fin n→Fin N} (hf:Function.Injective f) (h:n<m):
      assignmentExponent v f≠assignmentExponent w g:=by
  intro E
  have F: (occupied (assignmentExponent v f)).card=m:=(full_occupation_iff v f).mpr hf
  rw [E] at F
  have J:=D4FluxActualTraceAssignmentLeadingRows.occupied_card_le w g
  omega
end AdS4CFT3.D4FluxActualBargmannInjectiveContractions
#print axioms AdS4CFT3.D4FluxActualBargmannInjectiveContractions.actualMatchEquiv
#print axioms AdS4CFT3.D4FluxActualBargmannInjectiveContractions.injective_factorial
