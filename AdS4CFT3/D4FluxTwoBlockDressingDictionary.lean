import AdS4CFT3.D4FluxTwoBlockCoefficientExtraction
import AdS4CFT3.D4FluxAnyRankFlavorCharacter

/-! # Product magnetic strata: a complete entangled two-block operator dictionary

A joint polynomial in both pairs of square matrices need not factor.
The independent residual color laws instead give a unique *sum* of
left basis operators times right covariants. The coefficients are
regular explicit extractions from the original polynomial, valid
also at zeros and repeated eigenvalues. No independence ansatz for
the chiral state and no division by a discriminant is assumed. -/
noncomputable section
namespace AdS4CFT3.D4FluxTwoBlockDressingDictionary
open MvPolynomial Module
open D4FluxAnyRankWeylCoefficientSpace (space States transform amp)
open D4FluxAnyRankFlavorCharacter (coordEquiv)
open D4FluxTwoBlockCoefficientExtraction (Joint Correct sliceR sliceL jointValue extract extraction right_charge at_right at_left left_coordinate)
open D4FluxTwoFlavorColorLaw (Ind P law val)
def basis (n p:ℕ):Basis (States n p) ℂ (space n p):=(Pi.basisFun ℂ (States n p)).map (coordEquiv n p).symm
theorem coefficient {n p:ℕ} (F:space n p) (s:States n p):(basis n p).repr F s=amp F s:=by
  simp [basis,coordEquiv,D4FluxAnyRankWeylCoefficientSpace.transform]
def synthesis {n m p q:ℕ} (G:States n p→space m q):Joint n m:=
  ∑s,rename Sum.inl (basis n p s).val*rename Sum.inr (G s).val
theorem evaluation {n m p q:ℕ} (G:States n p→space m q) (x:Ind n→ℂ) (y:Ind m→ℂ):
    jointValue (synthesis G) x y=∑s,eval x (basis n p s).val*eval y (G s).val := by
  simp [synthesis,jointValue,eval_rename,Function.comp_def]
theorem right_slice {n m p q:ℕ} (G:States n p→space m q) (y:Ind m→ℂ):
    sliceR (synthesis G) y=(∑s,eval y (G s).val • basis n p s :space n p).val := by
  apply MvPolynomial.funext;intro x;rw [at_right,evaluation]
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,MvPolynomial.smul_eq_C_mul,map_sum,map_mul,eval_C]
  apply Finset.sum_congr rfl;intro s _;ring
theorem left_slice {n m p q:ℕ} (G:States n p→space m q) (x:Ind n→ℂ):
    sliceL (synthesis G) x=(∑s,eval x (basis n p s).val • G s:space m q).val := by
  apply MvPolynomial.funext;intro y;rw [at_left,evaluation]
  simp [Submodule.coe_sum,MvPolynomial.smul_eq_C_mul]
theorem creates {n m p q:ℕ} (G:States n p→space m q):Correct p q (synthesis G):=by
  constructor
  · intro y;rw [right_slice];exact Subtype.property _
  · intro x;rw [left_slice];exact Subtype.property _
def family {n m p q:ℕ} {F:Joint n m} (H:Correct p q F):States n p→space m q:=
  fun s=>⟨extract F s,right_charge H s⟩
theorem rebuild {n m p q:ℕ} {F:Joint n m} (H:Correct p q F):synthesis (family H)=F := by
  apply MvPolynomial.funext;intro z
  let x:Ind n→ℂ:=fun i=>z (.inl i)
  let y:Ind m→ℂ:=fun i=>z (.inr i)
  have split:Sum.elim x y=z:=funext fun a=>by cases a <;>rfl
  change eval z (synthesis _) = eval z F
  rw [←split];change jointValue (synthesis _) x y=jointValue F x y
  rw [←at_right,←at_right,right_slice]
  congr 2
  let M:space n p:=⟨sliceR F y,H.left y⟩
  have q:∀s,(basis n p).repr M s=eval y ((family H) s).val:=fun s=>(coefficient M s).trans (left_coordinate H s y)
  have proof:=(basis n p).sum_repr M
  simp_rw [q] at proof
  exact congrArg Subtype.val proof
theorem coefficient_unique {n m p q:ℕ} (G:States n p→space m q) (s:States n p):
    extract (synthesis G) s=(G s).val := by
  apply MvPolynomial.funext;intro y
  let W:space n p:=⟨sliceR (synthesis G) y,(creates G).left y⟩
  have b:W=∑t,eval y (G t).val • basis n p t:=Subtype.ext (right_slice G y)
  calc eval y (extract (synthesis G) s)=amp W s:=(left_coordinate (creates G) s y).symm
       _=(basis n p).repr W s:=(coefficient W s).symm
       _=eval y (G s).val:=by rw [b];simp [Finsupp.single_apply]
theorem classification {n m p q:ℕ} (F:Joint n m):Correct p q F ↔ ∃!G:States n p→space m q,synthesis G=F := by
  constructor
  · intro H;refine ⟨family H,rebuild H,?_⟩
    intro G eq;funext s;apply Subtype.ext;change (G s).val=extract F s;rw [←eq,coefficient_unique]
  · rintro ⟨G,rfl,_⟩;exact creates G
end AdS4CFT3.D4FluxTwoBlockDressingDictionary
#print axioms AdS4CFT3.D4FluxTwoBlockDressingDictionary.classification
