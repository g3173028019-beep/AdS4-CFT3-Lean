import AdS4CFT3.D4FluxAnyRankTwoFlavorClassification
import AdS4CFT3.D4FluxAnyRankFlavorAction
import Mathlib.LinearAlgebra.Trace

/-! # Exact flavor character of an arbitrary repeated color-flux block

The Weyl coefficient transform is an isomorphism, not a prescription
to symmetrize arbitrary weakly coupled colors. Its input is the
actual two-node matrix-polynomial covariant space, and its output is
functions on unordered n-tuples of binary single-color occupations.
The microscopic SU(2) Cartan acts diagonally there, giving the full
Symⁿ(Symᵖ ℂ²) character including p=0, n=0, and r=±1. -/
noncomputable section
namespace AdS4CFT3.D4FluxAnyRankFlavorCharacter
open Matrix Complex
open D4FluxAnyRankWeylCoefficientSpace (space States transform representative ordered_rep)
open D4FluxAnyRankFlavorAction (action weight intertwines)
open D4FluxAnyRankTwoFlavorClassification (physical_dimension)
def coordEquiv (n p:ℕ):space n p≃ₗ[ℂ](States n p→ℂ):=by
  apply LinearEquiv.ofBijective (transform n p)
  have e:Module.finrank ℂ (space n p)=Module.finrank ℂ (States n p→ℂ):=by
    rw [physical_dimension];simp [States,Module.finrank_pi_fintype,Sym.card_sym_eq_choose,show p+1+n-1=n+p by omega]
  have i:=D4FluxAnyRankWeylCoefficientSpace.injective n p
  exact ⟨i,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank e).mp i⟩
def oneWeight (p:ℕ) (r:ℂ) (u:Fin (p+1)):ℂ:=r^(p-u.val)*r⁻¹^u.val
def symmetricCharacter (n p:ℕ) (r:ℂ):ℂ:=
  ∑s:States n p,(s.val.map (oneWeight p r)).prod
theorem multiset_weight (n p:ℕ) (r:ℂ) (s:States n p):
    (s.val.map (oneWeight p r)).prod=weight r (representative s) := by
  have e:=congrArg Subtype.val (ordered_rep s)
  rw [←e];simp [ABJM.forgetOrdering,Multiset.map_map,weight,oneWeight,Finset.prod,Function.comp_def]
theorem diagonal_action (n p:ℕ) (r:ℂ):
    (coordEquiv n p).conj (action n p r)=
      (diagonal (fun s:States n p=>weight r (representative s))).mulVecLin := by
  apply LinearMap.ext;intro G;funext s
  let e:=coordEquiv n p
  change transform n p (action n p r (e.symm G)) s=_
  rw [intertwines]
  have q:transform n p (e.symm G)=G:=e.apply_symm_apply G
  rw [q];simp [Matrix.mulVecLin_apply,Matrix.mulVec_diagonal]
theorem trace (n p:ℕ) (r:ℂ):LinearMap.trace ℂ (space n p) (action n p r)=symmetricCharacter n p r := by
  rw [←LinearMap.trace_conj' (action n p r) (coordEquiv n p),diagonal_action,
    Matrix.trace_mulVecLin_eq,Matrix.trace_diagonal,symmetricCharacter];simp_rw [multiset_weight]
theorem unrefined (n p:ℕ):symmetricCharacter n p 1=((n+p).choose n:ℕ) := by
  have w:(oneWeight p (1:ℂ))=fun _=>1:=by funext u;simp [oneWeight]
  simp [symmetricCharacter,w,States,Sym.card_sym_eq_choose,show p+1+n-1=n+p by omega]
end AdS4CFT3.D4FluxAnyRankFlavorCharacter
#print axioms AdS4CFT3.D4FluxAnyRankFlavorCharacter.trace
