import AdS4CFT3.D4FluxActualTraceCollisionNormalForm
import AdS4CFT3.D4FluxActualMultiflavorOrbitTraceGeneration

/-! # Leading occupied-row sector of a true trace word

Expanding actual traces assigns each positive formal row letter to
one of the N physical colors. The resulting genuine Cartesian
monomial has an occupied row precisely when that color is hit.
In particular a word of length m can occupy at most m branes;
exactly m occupied branes means the assignment is injective.
In that case the actual Cartesian exponent determines the entire
original formal monomial, because all nonzero rows are recovered
without collisions. This is the triangularity needed to prove that
the trace collision relations are *all* algebraic relations.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTraceAssignmentLeadingRows
open MvPolynomial
open D4FluxActualDressedAlternantPieri (Polys)
open D4FluxActualSingleFlavorDressingImage (ActualExponent)
open D4FluxActualMultiflavorResidualRing (row weight rowExponent rowExponent_entry rowMonomial trace)
open D4FluxActualUniversalTraceCollisionRelations (Letter Formal traceMap topWord)
open D4FluxActualTraceCollisionNormalForm (word)
variable {N k m:ℕ}
def assignmentExponent (v:Fin m→Letter k) (f:Fin m→Fin N):ActualExponent N:=
  ∑j:Fin m,rowExponent (f j) (v j).val
theorem row_assignment (v:Fin m→Letter k) (f:Fin m→Fin N) (i:Fin N):
    row (assignmentExponent v f) i=∑j:Fin m,if f j=i then (v j).val else 0:=by
  classical
  funext a
  simp only [assignmentExponent,row,Finset.sum_apply',rowExponent_entry,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  by_cases E:f j=i <;> simp [E,Ne.symm]
theorem row_weight (v:Fin m→Letter k) (f:Fin m→Fin N) (i:Fin N):
    weight (row (assignmentExponent v f) i)=∑j:Fin m,if f j=i then weight (v j).val else 0:=by
  classical
  rw [row_assignment]
  unfold weight
  simp only [Finset.sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro j _
  by_cases H:f j=i <;>simp [H]
def occupied (d:ActualExponent N):Finset (Fin N):=
  Finset.univ.filter (fun i=>0<weight (row d i))
theorem occupied_iff (v:Fin m→Letter k) (f:Fin m→Fin N) (i:Fin N):
    i∈occupied (assignmentExponent v f)↔i∈Set.range f:=by
  classical
  simp only [occupied,Finset.mem_filter,Finset.mem_univ,true_and,row_weight,Set.mem_range]
  constructor
  · intro H
    by_contra! E
    have G:(∑j:Fin m,if f j=i then weight (v j).val else 0)=0:=by
      apply Finset.sum_eq_zero;intro j _;simp [E j]
    omega
  · rintro ⟨j,E⟩
    have G:(if f j=i then weight (v j).val else 0)≤
        ∑l:Fin m,if f l=i then weight (v l).val else 0:=
      Finset.single_le_sum (f:=fun l=>if f l=i then weight (v l).val else 0) (fun l _=>Nat.zero_le _) (Finset.mem_univ j)
    simpa [E] using lt_of_lt_of_le (by simpa [E] using (v j).property.2) G
theorem occupied_image (v:Fin m→Letter k) (f:Fin m→Fin N):
    occupied (assignmentExponent v f)=Finset.univ.image f:=by
  classical
  ext i
  rw [occupied_iff]
  simp
theorem occupied_card_le (v:Fin m→Letter k) (f:Fin m→Fin N):
    (occupied (assignmentExponent v f)).card≤m:=by
  classical
  rw [occupied_image]
  exact Finset.card_image_le.trans_eq (by simp)
theorem full_occupation_iff (v:Fin m→Letter k) (f:Fin m→Fin N):
    (occupied (assignmentExponent v f)).card=m↔Function.Injective f:=by
  classical
  rw [occupied_image]
  have E:(Finset.univ:Finset (Fin m)).card=m:=by simp
  have F:((Finset.univ:Finset (Fin m)).image f).card=(Finset.univ:Finset (Fin m)).card ↔ Set.InjOn f (↑(Finset.univ:Finset (Fin m))):=Finset.card_image_iff
  rw [E] at F
  exact F.trans (by simp [Set.InjOn,Function.Injective])
theorem injected_row (v:Fin m→Letter k) (f:Fin m→Fin N) (H:Function.Injective f) (j:Fin m):
    row (assignmentExponent v f) (f j)=(v j).val:=by
  classical
  rw [row_assignment]
  simp_rw [H.eq_iff]
  rw [Finset.sum_ite_eq'];simp
def rowSymbol (d:ActualExponent N) (i:Fin N):Formal k:=
  if H:k∣weight (row d i) ∧ 0<weight (row d i) then X (⟨row d i,H⟩:Letter k) else 1
def recoveredWord (d:ActualExponent N):Formal k:=∏i:Fin N,rowSymbol d i
theorem recovered_on_injection (v:Fin m→Letter k) (f:Fin m→Fin N) (H:Function.Injective f):
    recoveredWord (k:=k) (assignmentExponent v f)=word v:=by
  classical
  let d:=assignmentExponent v f
  have E(i:Fin N):i∉occupied d → rowSymbol (k:=k) d i=1:=by
    intro h
    have Z:¬0<weight (row d i):=by simpa [occupied] using h
    rw [rowSymbol,dif_neg (fun h=>Z h.2)]
  have T:(∏i:Fin N,rowSymbol (k:=k) d i)=∏i∈occupied d,rowSymbol (k:=k) d i:=by
    symm
    exact Finset.prod_subset (Finset.subset_univ _) (fun i _ h=>E i h)
  rw [recoveredWord,T,show occupied d=Finset.univ.image f from occupied_image v f,Finset.prod_image]
  · unfold word topWord
    apply Finset.prod_congr rfl;intro j _
    dsimp only [d]
    rw [rowSymbol,injected_row v f H j,dif_pos (v j).property]
  · intro i _ j _ e;exact H e
theorem trace_word_expansion (v:Fin m→Letter k):
    traceMap N k (word v)=
      ∑f:Fin m→Fin N,monomial (assignmentExponent v f) 1:=by
  classical
  unfold word topWord
  rw [map_prod]
  simp only [traceMap,aeval_X]
  unfold trace
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl;intro f _
  simp only [rowMonomial,assignmentExponent,monomial_sum_one]
end AdS4CFT3.D4FluxActualTraceAssignmentLeadingRows
#print axioms AdS4CFT3.D4FluxActualTraceAssignmentLeadingRows.recovered_on_injection
#print axioms AdS4CFT3.D4FluxActualTraceAssignmentLeadingRows.trace_word_expansion
