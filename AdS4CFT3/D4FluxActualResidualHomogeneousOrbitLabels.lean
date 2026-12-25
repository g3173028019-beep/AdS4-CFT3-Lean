import AdS4CFT3.D4FluxActualFiniteTupleWeylOrbits
import AdS4CFT3.D4FluxActualMultiflavorGeneratorCount

/-! # Complete multiset labels for the homogeneous four-flavor residual ring

In the genuine holomorphic k-level residual gauge ring, the degree
of an individual brane is an arbitrary multiple of k. At fixed
*total* degree D every row has weight ≤D, so the allowed alphabet
is finite. The actual ordered exponent tuples of degree D are
precisely those alphabet-valued tuples whose sum is D. Their
actual permutation orbits are weighted multisets of size N
and total weight D. This includes all distributions of flux,
rather than imposing one equal-flux shell on every brane. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualResidualHomogeneousOrbitLabels
open D4FluxActualSingleFlavorDressingImage (ActualExponent permuteSlots)
open D4FluxActualMultiflavorResidualRing (Row row weight allowed)
open D4FluxActualFiniteTupleWeylOrbits (bag bag_permute bag_surjective actual_Weyl_orbit_iff)
variable {N k D:ℕ}
abbrev RowAlphabet (k D:ℕ):={r:Row//k∣weight r ∧ weight r≤D}
instance (k D:ℕ):Fintype (RowAlphabet k D):=Fintype.ofInjective
  (fun r a=>(⟨r.val a,by
    exact Nat.lt_succ_of_le ((Finset.single_le_sum (fun b _=>Nat.zero_le (r.val b))
      (Finset.mem_univ a)).trans r.property.2)⟩:Fin (D+1)))
  (by intro r s E;apply Subtype.ext;funext a;exact congrArg Fin.val (congrFun E a))
local instance (k D:ℕ):DecidableEq (RowAlphabet k D):=Classical.decEq _
def assignmentWeight (t:Fin N→RowAlphabet k D):ℕ:=∑i:Fin N,weight (t i).val
def bagWeight (s:Sym (RowAlphabet k D) N):ℕ:=(s.val.map (fun r=>weight r.val)).sum
abbrev Assignment (N k D:ℕ):={t:Fin N→RowAlphabet k D//assignmentWeight t=D}
abbrev Label (N k D:ℕ):={s:Sym (RowAlphabet k D) N//bagWeight s=D}
local instance (N k D:ℕ):DecidablePred (fun t:Fin N→RowAlphabet k D=>assignmentWeight t=D):=
  Classical.decPred _
local instance (N k D:ℕ):DecidablePred (fun s:Sym (RowAlphabet k D) N=>bagWeight s=D):=
  Classical.decPred _
instance (N k D:ℕ):Fintype (Assignment N k D):=inferInstance
instance (N k D:ℕ):Fintype (Label N k D):=inferInstance
theorem bagWeight_of_assignment (t:Fin N→RowAlphabet k D):
    bagWeight (bag t)=assignmentWeight t:=by
  simp [bagWeight,bag,assignmentWeight,List.sum_ofFn]
def label (t:Assignment N k D):Label N k D:=
  ⟨bag t.val,(bagWeight_of_assignment t.val).trans t.property⟩
theorem label_surjective:Function.Surjective (label (N:=N) (k:=k) (D:=D)):=by
  intro s
  obtain ⟨t,ht⟩:=bag_surjective s.val
  refine ⟨⟨t,?_⟩,Subtype.ext ht⟩
  rw [←bagWeight_of_assignment,ht]
  exact s.property
def permute (π:Equiv.Perm (Fin N)):Equiv.Perm (Assignment N k D) where
  toFun t:=⟨t.val∘π.symm,by
    rw [assignmentWeight]
    exact (Equiv.sum_comp π.symm (fun i=>weight (t.val i).val)).trans t.property⟩
  invFun t:=⟨t.val∘π,by
    rw [assignmentWeight]
    exact (Equiv.sum_comp π (fun i=>weight (t.val i).val)).trans t.property⟩
  left_inv t:=by apply Subtype.ext;funext i;simp
  right_inv t:=by apply Subtype.ext;funext i;simp
theorem label_permute (t:Assignment N k D) (π:Equiv.Perm (Fin N)):
    label (permute π t)=label t:=Subtype.ext (bag_permute π.symm t.val)
theorem label_eq_iff (t u:Assignment N k D):
    label t=label u ↔ ∃π:Equiv.Perm (Fin N),t=permute π u:=by
  constructor
  · intro H
    obtain ⟨π,E⟩:=(actual_Weyl_orbit_iff t.val u.val).mp (congrArg Subtype.val H)
    refine ⟨π.symm,Subtype.ext ?_⟩
    change t.val=u.val∘π.symm.symm
    rw [Equiv.symm_symm];exact E
  · rintro ⟨π,rfl⟩;exact label_permute u π
def actualExponent (t:Assignment N k D):ActualExponent N:=
  Finsupp.equivFunOnFinite.symm (fun ia=>(t.val ia.1).val ia.2)
theorem actualExponent_injective:Function.Injective (actualExponent (N:=N) (k:=k) (D:=D)):=by
  intro t u E
  apply Subtype.ext
  funext i
  apply Subtype.ext
  funext a
  exact congrArg (fun d:ActualExponent N=>d (i,a)) E
theorem degree_split (d:ActualExponent N):d.degree=∑i:Fin N,weight (row d i):=by
  rw [Finsupp.degree_eq_sum,Fintype.sum_prod_type]
  rfl
theorem actualExponent_conditions (t:Assignment N k D):
    allowed k (actualExponent t) ∧ (actualExponent t).degree=D:=by
  constructor
  · intro i;exact (t.val i).property.1
  · rw [degree_split]
    exact t.property
theorem actualExponent_surj (d:ActualExponent N) (H:allowed k d) (E:d.degree=D):
    ∃t:Assignment N k D,actualExponent t=d:=by
  let t:Fin N→RowAlphabet k D:=fun i=>⟨row d i,H i,by
    rw [←E,degree_split]
    exact Finset.single_le_sum (fun j _=>Nat.zero_le (weight (row d j))) (Finset.mem_univ i)⟩
  have T:assignmentWeight t=D:=by
    change (∑i:Fin N,weight (row d i))=D
    exact (degree_split d).symm.trans E
  refine ⟨⟨t,T⟩,?_⟩
  ext ia;rcases ia with ⟨i,a⟩;rfl
theorem actualExponent_permute (π:Equiv.Perm (Fin N)) (t:Assignment N k D):
    (actualExponent t).mapDomain (permuteSlots π)=actualExponent (permute π t):=by
  ext ia
  change ((actualExponent t).mapDomain (π.prodCongr (Equiv.refl (Fin 4)))) ia=_
  rw [Finsupp.mapDomain_equiv_apply]
  rcases ia with ⟨i,a⟩
  rfl
end AdS4CFT3.D4FluxActualResidualHomogeneousOrbitLabels
#print axioms AdS4CFT3.D4FluxActualResidualHomogeneousOrbitLabels.label_eq_iff
#print axioms AdS4CFT3.D4FluxActualResidualHomogeneousOrbitLabels.actualExponent_surj
