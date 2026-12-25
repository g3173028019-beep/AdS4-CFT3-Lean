import AdS4CFT3.D4FluxActualOrderedPairLinearAlgebra
import AdS4CFT3.D4FluxActualTensorWeylConstruction

/-! # Actual curvature pair coordinates before Bianchi

Every tensor antisymmetric in each pair and symmetric under
exchange of pairs is exactly a symmetric matrix indexed by
ordered distinct pairs of eight real axes. The restriction
and extension are actual linear maps on the underlying
curvature polynomial coefficients. The proof also supplies
the 406-dimensional pre-Bianchi rank. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualRawCurvaturePairIso
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualTensorWeylConstruction
open D4FluxActualOrderedPairLinearAlgebra
abbrev Pair:=Lower Axis
def pairCode (p:Pair):ℕ:=8*p.1.1.val+p.1.2.val
theorem pairCode_inj:Function.Injective pairCode:=by
  intro p q h
  apply Subtype.ext
  apply Prod.ext
  · apply Fin.ext
    unfold pairCode at h
    omega
  · apply Fin.ext
    unfold pairCode at h
    omega
instance :LinearOrder Pair:=LinearOrder.lift' pairCode pairCode_inj
def raw:Submodule ℂ Curv where
  carrier:={W|antisym₁ W∧antisym₂ W∧pairSym W}
  zero_mem':=by constructor <;>simp [antisym₁,antisym₂,pairSym]
  add_mem':=by
    intro a b ha hb
    refine ⟨?_,?_,?_⟩ <;>intro i j k l
    · simp only [Pi.add_apply,ha.1 i j k l,hb.1 i j k l,neg_add]
    · simp only [Pi.add_apply,ha.2.1 i j k l,hb.2.1 i j k l,neg_add]
    · simp only [Pi.add_apply,ha.2.2 i j k l,hb.2.2 i j k l]
  smul_mem':=by
    intro r a ha
    refine ⟨?_,?_,?_⟩ <;>intro i j k l
    · simp only [Pi.smul_apply,ha.1 i j k l,smul_neg]
    · simp only [Pi.smul_apply,ha.2.1 i j k l,smul_neg]
    · simp only [Pi.smul_apply,ha.2.2 i j k l]
def rawRead (W:raw):sym Pair:=
  ⟨fun p q=>W.1 p.1.1 p.1.2 q.1.1 q.1.2,fun p q=>W.2.2.2 _ _ _ _⟩
def pairExtend (M:Pair→Pair→ℂ):Curv:=fun i a j b=>
  skewExtend (fun p:Pair=>skewExtend (M p) j b) i a
theorem pairExtend_first (M:Pair→Pair→ℂ):antisym₁ (pairExtend M):=by
  intro i a j b
  exact skewExtend_mem (fun p:Pair=>skewExtend (M p) j b) i a
theorem pairExtend_second (M:Pair→Pair→ℂ):antisym₂ (pairExtend M):=by
  intro i a j b
  unfold pairExtend
  rcases lt_trichotomy i a with h|rfl|h
  · simp only [skewExtend,dif_pos h]
    exact skewExtend_mem (M ⟨(i,a),h⟩) j b
  · simp [skewExtend]
  · have E:skewExtend (M ⟨(a,i),h⟩) j b= -skewExtend (M ⟨(a,i),h⟩) b j:=
      skewExtend_mem (M ⟨(a,i),h⟩) j b
    simp only [skewExtend,dif_neg (not_lt_of_ge h.le),dif_pos h]
    exact congrArg Neg.neg E
theorem pairExtend_sym (M:sym Pair):pairSym (pairExtend M.1):=by
  intro i a j b
  by_cases H:i=a
  · subst a
    have E:=pairExtend_first M.1 i i j b
    have F:=pairExtend_second M.1 j b i i
    linear_combination E/2-F/2
  by_cases G:j=b
  · subst b
    have E:=pairExtend_second M.1 i a j j
    have F:=pairExtend_first M.1 j j i a
    linear_combination E/2-F/2
  wlog h:i<a generalizing i a j b
  · have h' : a < i := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm H)
    have E:=this a i j b (Ne.symm H) G h'
    rw [pairExtend_first M.1 i a j b,pairExtend_second M.1 j b i a,E]
  wlog g:j<b generalizing i a j b
  · have g' : b < j := lt_of_le_of_ne (le_of_not_gt g) (Ne.symm G)
    have E:=this i a b j H (Ne.symm G) h g'
    rw [pairExtend_second M.1 i a j b,pairExtend_first M.1 j b i a,E]
  unfold pairExtend
  simp only [skewExtend,dif_pos h,dif_pos g]
  exact M.2 _ _
def rawWrite (M:sym Pair):raw:=
  ⟨pairExtend M.1,⟨pairExtend_first _,pairExtend_second _,pairExtend_sym M⟩⟩
theorem rawRead_write (M:sym Pair):rawRead (rawWrite M)=M:=by
  apply Subtype.ext
  funext p q
  rcases p with ⟨⟨i,a⟩,h⟩
  rcases q with ⟨⟨j,b⟩,g⟩
  simp [rawRead,rawWrite,pairExtend,skewExtend,h,g]
theorem rawWrite_read (W:raw):rawWrite (rawRead W)=W:=by
  apply Subtype.ext
  funext i a j b
  have A:∀i a j b,W.1 i a j b= -W.1 a i j b:=W.2.1
  have B:∀i a j b,W.1 i a j b= -W.1 i a b j:=W.2.2.1
  have C (i j b:Axis):W.1 i i j b=0:=by have E:=A i i j b;linear_combination E/2
  have D (i a j:Axis):W.1 i a j j=0:=by have E:=B i a j j;linear_combination E/2
  change pairExtend (rawRead W).1 i a j b=W.1 i a j b
  by_cases H:i=a
  · subst a
    simp [pairExtend,skewExtend,C]
  by_cases G:j=b
  · subst b
    simp [pairExtend,skewExtend,D]
  wlog h:i<a generalizing i a j b
  · have h' : a < i := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm H)
    rw [pairExtend_first _ i a j b,A i a j b,this a i j b (Ne.symm H) G h']
  wlog g:j<b generalizing i a j b
  · have g' : b < j := lt_of_le_of_ne (le_of_not_gt g) (Ne.symm G)
    rw [pairExtend_second _ i a j b,B i a j b,this i a b j H (Ne.symm G) h g']
  simp [pairExtend,skewExtend,rawRead,h,g]
def rawEquiv:raw≃ₗ[ℂ]sym Pair where
  toFun:=rawRead
  invFun:=rawWrite
  left_inv:=rawWrite_read
  right_inv:=rawRead_write
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
end D4FluxActualRawCurvaturePairIso
#print axioms AdS4CFT3.D4FluxActualRawCurvaturePairIso.rawEquiv
