import AdS4CFT3.D4FluxActualAmbientHodgeStar

/-! # The genuine constant four-form helicity spaces have rank 35

Pair every actual four-index exterior basis with its complement.
Exactly one member of each pair contains the first coordinate.
The ± Hodge eigenvectors are the sum or difference of the two
signed basis wedges, with independent coefficients read off on
that chosen half. Conversely the Hodge eigen-equation determines
the other coefficient of each pair. Thus both eigenspaces have
exactly 35 dimensions before any sphere or lens restriction. -/
noncomputable section
namespace AdS4CFT3.D4FluxAmbientMiddleFormHelicity
open D4FluxActualAmbientExteriorForms (A)
open D4FluxActualAmbientHodgeStar (S exbasis complement mem_complement complement_complement comp_card sign
  hodgeA hodge_basis fourForms hodge_four_closed hodge_four_square)
open D4FluxAmbientFormOscillator (Axis)
def epsilon (heavy:Bool):ℂ:=if heavy then 1 else -1
theorem eps_sq (heavy:Bool):epsilon heavy*epsilon heavy=1:=by cases heavy <;>norm_num [epsilon]
abbrev Half:Type:={s:S//s.card=4∧(0:Axis)∈s}
theorem half_card:Fintype.card Half=35:=by decide
def eigenspace (heavy:Bool):Submodule ℂ A:=
  fourForms⊓LinearMap.ker (hodgeA-epsilon heavy • LinearMap.id)
theorem eigenspace_mem (heavy:Bool) (a:A):a∈eigenspace heavy↔
    a∈fourForms∧hodgeA a=epsilon heavy • a:=by
  simp only [eigenspace,Submodule.mem_inf,LinearMap.mem_ker,LinearMap.sub_apply,
    LinearMap.smul_apply,LinearMap.id_apply,sub_eq_zero]

def pairMode (heavy:Bool) (s:Half):A:=exbasis s.1+epsilon heavy • hodgeA (exbasis s.1)
theorem basis_four (s:Half):exbasis s.1∈fourForms:=Submodule.subset_span ⟨s.1,s.2.1,rfl⟩
theorem pairMode_mem (heavy:Bool) (s:Half):pairMode heavy s∈eigenspace heavy:=by
  apply (eigenspace_mem heavy _).mpr
  refine ⟨fourForms.add_mem (basis_four s) (fourForms.smul_mem _ (hodge_four_closed (basis_four s))),?_⟩
  rw [pairMode,map_add,map_smul,hodge_four_square (basis_four s),smul_add,smul_smul,eps_sq,one_smul,add_comm]

def repr (a:A) (s:S):ℂ:=exbasis.repr a s
theorem repr_basis (s t:S):repr (exbasis s) t=if s=t then 1 else 0:=by
  simp [repr,Module.Basis.repr_self,Finsupp.single_apply,eq_comm]
theorem chosen_ne_comp (s t:Half):complement s.1≠t.1:=by
  intro E
  exact (mem_complement _ _).mp (show (0:Axis)∈complement s.1 from E.symm ▸ t.2.2) s.2.2
theorem repr_pair (heavy:Bool) (s t:Half):repr (pairMode heavy s) t.1=if s=t then 1 else 0:=by
  rw [pairMode,hodge_basis,smul_smul]
  simp only [repr,map_add,map_smul,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
  change repr (exbasis s.1) t.1+epsilon heavy*sign s.1*repr (exbasis (complement s.1)) t.1=_
  rw [repr_basis,repr_basis,if_neg (chosen_ne_comp s t),mul_zero,add_zero]
  congr 1
  exact propext Subtype.ext_iff.symm

def map (heavy:Bool):(Half→ℂ)→ₗ[ℂ] eigenspace heavy where
  toFun r:=⟨∑s:Half,r s • pairMode heavy s,(eigenspace heavy).sum_mem
    fun s _=>(eigenspace heavy).smul_mem _ (pairMode_mem heavy s)⟩
  map_add' r q:=by
    apply Subtype.ext
    simp [add_smul,Finset.sum_add_distrib]
  map_smul' c r:=by
    apply Subtype.ext
    simp [Finset.smul_sum,smul_smul]
theorem read_chosen (heavy:Bool) (r:Half→ℂ) (t:Half):repr (map heavy r).1 t.1=r t:=by
  change repr (∑s:Half,r s • pairMode heavy s) t.1=_
  simp only [repr,map_sum,map_smul,Finsupp.sum_apply,Finsupp.smul_apply,smul_eq_mul]
  change (∑s:Half,r s*repr (pairMode heavy s) t.1)=_
  rw [Finset.sum_eq_single t]
  · simp [repr_pair]
  · intro s _ hs;simp [repr_pair,hs]
  · simp
theorem map_injective (heavy:Bool):Function.Injective (map heavy):=by
  intro r q H
  funext t
  have E:=congrArg (fun x:eigenspace heavy=>repr x.1 t.1) H
  simpa only [read_chosen] using E

theorem repr_four (a:A) (h:a∈fourForms) (s:S) (hs:s.card≠4):repr a s=0:=by
  induction h using Submodule.span_induction with
  | mem a h=>
    rcases h with ⟨t,ht,rfl⟩
    have E:t≠s:=fun E=>hs (E ▸ ht)
    simp [repr_basis,E]
  | zero=>simp [repr]
  | add a b _ _ ha hb=>simp [repr,map_add,Finsupp.add_apply,show exbasis.repr a s=0 from ha,
      show exbasis.repr b s=0 from hb]
  | smul r a _ ha=>simp [repr,map_smul,Finsupp.smul_apply,show exbasis.repr a s=0 from ha]
theorem repr_smul (r:ℂ) (a:A) (s:S):repr (r • a) s=r*repr a s:=by
  simp [repr,map_smul,smul_eq_mul]
theorem repr_sum {J:Type*} (F:J→A) (t:Finset J) (s:S):
    repr (∑j∈t,F j) s=∑j∈t,repr (F j) s:=by
  simp [repr,map_sum,Finsupp.sum_apply]
theorem repr_hodge (a:A) (s:S):
    repr (hodgeA a) (complement s)=sign s*repr a s:=by
  have E:=congrArg (fun x:A=>repr (hodgeA x) (complement s)) (exbasis.sum_repr a)
  rw [map_sum,repr_sum] at E
  simp only [map_smul,hodge_basis,repr_smul,repr_basis] at E
  rw [←E,Finset.sum_eq_single s]
  · simp [repr,mul_comm]
  · intro t _ ht
    have H:complement t≠complement s:=fun E=>ht (by rw [←complement_complement t,←complement_complement s,E])
    simp [H]
  · simp
theorem pair_relation (heavy:Bool) {a:A} (h:hodgeA a=epsilon heavy • a) (s:S):
    repr a (complement s)=epsilon heavy*sign s*repr a s:=by
  have E:=repr_hodge a s
  rw [h] at E
  simp only [repr,map_smul,Finsupp.smul_apply,smul_eq_mul] at E
  change epsilon heavy*repr a (complement s)=_ at E
  have H:=congrArg (fun x:ℂ=>epsilon heavy*x) E
  rw [←mul_assoc,eps_sq,one_mul] at H
  simpa [repr,mul_assoc] using H

theorem map_surjective (heavy:Bool):Function.Surjective (map heavy):=by
  intro a
  let r:Half→ℂ:=fun t=>repr a.1 t.1
  refine ⟨r,?_⟩
  apply Subtype.ext
  apply exbasis.repr.injective
  apply Finsupp.ext
  intro s
  change repr (map heavy r).1 s=repr a.1 s
  have HA:=(eigenspace_mem heavy (map heavy r).1).mp (map heavy r).2
  have HB:=(eigenspace_mem heavy a.1).mp a.2
  by_cases hs:s.card=4
  · by_cases h:(0:Axis)∈s
    · exact read_chosen heavy r ⟨s,hs,h⟩
    · have hc:(complement s).card=4:=by have E:=comp_card s;omega
      let t:Half:=⟨complement s,hc,(mem_complement _ _).mpr h⟩
      have H:=read_chosen heavy r t
      have A1:=pair_relation heavy HA.2 (complement s)
      have A2:=pair_relation heavy HB.2 (complement s)
      rw [complement_complement] at A1 A2
      rw [A1,A2,H]
  · rw [repr_four _ HA.1 _ hs,repr_four _ HB.1 _ hs]
theorem rank (heavy:Bool):Module.finrank ℂ (eigenspace heavy)=35:=by
  have E:=LinearEquiv.ofBijective (map heavy) ⟨map_injective heavy,map_surjective heavy⟩
  rw [←E.finrank_eq,Module.finrank_fintype_fun_eq_card,half_card]
end D4FluxAmbientMiddleFormHelicity
#print axioms AdS4CFT3.D4FluxAmbientMiddleFormHelicity.rank
