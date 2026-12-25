import AdS4CFT3.D4FluxAllStrataDressingSpace

/-! # From separate gauge laws to genuine jointly regular dressings

Every allowed wavefunction on a finite list of full matter matrices
is realized by a polynomial in *all* matrix entries. Conversely,
among arbitrary joint polynomials, the independent physical laws
hold exactly for a unique linear combination of products of the
microscopic matrix-pencil basis. This rules out extra unseen
solutions on singular pencils and includes entangled insertions. -/
noncomputable section
namespace AdS4CFT3.D4FluxAllStrataRegularOperators
open MvPolynomial
open D4FluxTwoFlavorColorLaw (Ind)
open D4FluxAllStrataDressingSpace (Blocks Fields Labels sector dictionary evaluation_cons)
open D4FluxIndependentBlockSeparation (Field wave tabulate)
open D4FluxTwoBlockDressingDictionary (basis)
@[reducible] def Vars:Blocks→Type
  | []=>Empty
  | a::t=>Ind a.1⊕Vars t
abbrev Ring (t:Blocks):=MvPolynomial (Vars t) ℂ
def entries:(t:Blocks)→Fields t→Vars t→ℂ
  | [],_=>Empty.elim
  | a::t,z=>Sum.elim z.1 (entries t z.2)
theorem entries_onto (t:Blocks):Function.Surjective (entries t) := by
  induction t with
  | nil=>intro y;exact ⟨(),funext fun i=>nomatch i⟩
  | cons a t ih=>
    intro y;obtain ⟨v,e⟩:=ih (y∘Sum.inr)
    refine ⟨(y∘Sum.inl,v),funext fun i=>?_⟩
    cases i with
    | inl _=>rfl
    | inr i=>exact congrFun e i
def regular:(t:Blocks)→(Labels t→ℂ)→Ring t
  | [],q=>C (q ())
  | a::t,q=>∑s,rename Sum.inl (basis a.1 a.2 s).val*rename Sum.inr (regular t (fun u=>q (s,u)))
theorem evaluation (t:Blocks) (q:Labels t→ℂ) (z:Fields t):
    eval (entries t z) (regular t q)=(dictionary t q).val z := by
  induction t with
  | nil=>cases z;simp [regular,dictionary];rfl
  | cons a t ih=>
    rcases z with ⟨x,y⟩
    rw [evaluation_cons];simp only [regular,map_sum,map_mul,eval_rename]
    apply Finset.sum_congr rfl;intro s _
    change eval x (basis a.1 a.2 s).val*eval (entries t y) (regular t _) = _
    rw [ih];rfl
theorem polynomial_identity {t:Blocks} {F G:Ring t}
    (h:∀z:Fields t,eval (entries t z) F=eval (entries t z) G):F=G := by
  apply MvPolynomial.funext;intro v
  obtain ⟨z,rfl⟩:=entries_onto t v;exact h z
theorem exact_normal_form (t:Blocks) (F:Ring t):
    (fun z=>eval (entries t z) F)∈sector t ↔ ∃!q:Labels t→ℂ,regular t q=F := by
  constructor
  · intro H
    let f:sector t:=⟨fun z=>eval (entries t z) F,H⟩
    obtain ⟨q,h⟩:=(dictionary t).surjective f
    refine ⟨q,polynomial_identity (fun z=>(evaluation t q z).trans (congrFun (congrArg Subtype.val h) z)),?_⟩
    intro q' h';apply (dictionary t).injective;apply Subtype.ext;funext z
    rw [←evaluation,←evaluation,h'];exact (congrFun (congrArg Subtype.val h) z).symm.trans (evaluation t q z).symm
  · rintro ⟨q,rfl,_⟩
    have h:(fun z=>eval (entries t z) (regular t q))=(dictionary t q).val:=funext (evaluation t q)
    rw [h];exact (dictionary t q).property
end AdS4CFT3.D4FluxAllStrataRegularOperators
#print axioms AdS4CFT3.D4FluxAllStrataRegularOperators.exact_normal_form
