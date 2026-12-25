import AdS4CFT3.SingletonFlavorBorel
/-! Product of scalar constituents as an actual map on the oscillator
ket domain. It discards nonzero bosonic excitations and the wrong
chirality, and maps a conjugate constituent with its derived dual sign.
This projection is not asserted to be an interacting OPE. -/
noncomputable section
namespace AdS4CFT3.SingletonScalarSymbol
open SingletonKets SingletonBosons SingletonFermions SingletonRealization SingletonTensorStates SingletonFlavorRoots
open SingletonFlavorBorel GradedKetModel KetTensor ABJM ProtectedHarmonic MvPolynomial
set_option backward.isDefEq.respectTransparency false
abbrev P:=MixedPolynomial
def lab (b:Bool) (j:Fin 4):S:=if b then dualLabel j else holLabel j
def eps (b:Bool) (j:Fin 4):ℤ:=if b then dualSign j else 1
def slot (b:Bool) (j:Fin 4):MixedIndex:=if b then .inr j else .inl j
def scalarKet (b:Bool) (n m:ℕ) (j:Fin 4):V:=(eps b j:ℂ) • ket (n,m,lab b j)
def singleSymbol (b:Bool) (x:L S):P:=
  if x.1=0∧x.2.1=0 then ∑ j:Fin 4,if x.2.2=lab b j then (eps b j:ℂ) • X (slot b j) else 0 else 0
def letter (b:Bool):V→ₗ[ℂ]P:=fromKet (singleSymbol b)
private theorem injective : ∀ b c:Bool,∀ i j:Fin 4,lab b i=lab c j ↔ b=c ∧ i=j :=by decide
theorem all : ∀ s:S,∃ b:Bool,∃ i:Fin 4,s=lab b i:=by decide
theorem eps_sq : ∀ b:Bool,∀ j:Fin 4,eps b j*eps b j=1:=by decide

theorem letter_on (b c:Bool) (n m:ℕ) (j:Fin 4) :
    letter b (scalarKet c n m j)=if n=0∧m=0∧b=c then X (slot c j) else 0 := by
  change fromKet (singleSymbol b) ((eps c j:ℂ) • ket (n,m,lab c j))=_
  rw [map_smul,fromKet_apply]
  by_cases hn:n=0 <;> by_cases hm:m=0 <;> by_cases hc:b=c <;>
    simp [singleSymbol,hn,hm,hc,Ne.symm,injective,Finset.sum_ite_eq',Finset.sum_ite_eq,smul_smul,←Int.cast_mul,eps_sq,eq_comm] <;> aesop

def wordSymbol : (w:List Bool)→Labels w→P
  | [],_=>1
  | b::w,x=>singleSymbol b x.1*wordSymbol w x.2
def symbol (w:List Bool):Ket (Labels w)→ₗ[ℂ]P:=fromKet (wordSymbol w)
theorem on_pure (b:Bool) (w:List Bool) (x:V) (y:Ket (Labels w)):
    symbol (b::w) (pure x y)=letter b x*symbol w y := by
  have base (i:L S) (j:Labels w) : symbol (b::w) (pure (ket i) (ket j))=letter b (ket i)*symbol w (ket j):=by
    rw [pure_ket];simp [symbol,letter,wordSymbol]
  have inductionR (i:L S) (v:Ket (Labels w)) : symbol (b::w) (pure (ket i) v)=letter b (ket i)*symbol w v:=by
    induction v using Finsupp.induction_linear with
    | zero=>simp
    | add f g hf hg=>simp [hf,hg,mul_add]
    | single j c=>rw [single_as,pure_smul_r,map_smul,map_smul,base,mul_smul_comm]
  induction x using Finsupp.induction_linear with
  | zero=>simp
  | add f g hf hg=>simp [hf,hg,add_mul]
  | single i c=>rw [single_as,pure_smul_l,map_smul,map_smul,inductionR,smul_mul_assoc]

def raising (i j:Fin 4):P→ₗ[ℂ]P where
  toFun := raiseOp i j
  map_add' A B:=by simp [raiseOp,map_add,mul_add];ring
  map_smul' c A:=by simp [raiseOp,map_smul,mul_smul_comm,smul_sub]
theorem leibniz (i j:Fin 4) (f g:P) : raising i j (f*g)=raising i j f*g+f*raising i j g := by
  change raiseOp i j (f*g)=_;simp [raising,raiseOp,pderiv_mul,smul_eq_mul];ring

theorem generator_action (i j l:Fin 4) (b:Bool) : raising i j (X (slot b l))=
    if b then (if l=i then -X (.inr j) else 0) else (if l=j then X (.inl i) else 0) := by
  cases b
  · by_cases e:j=l
    · subst l;simp [raising,raiseOp,slot,Pi.single_apply]
    · simp [raising,raiseOp,slot,Pi.single_apply,e,Ne.symm e]
  · by_cases e:i=l
    · subst l;simp [raising,raiseOp,slot,Pi.single_apply]
    · simp [raising,raiseOp,slot,Pi.single_apply,e,Ne.symm e]

private theorem on_lift (i j:Fin 4) (h:i<j) (b:Bool) (n m:ℕ) (l:Fin 4) :
    root i j (scalarKet b n m l)=(if b then (if l=i then -scalarKet true n m j else 0) else
      (if l=j then scalarKet false n m i else 0)) := by
  cases b
  · simpa [scalarKet,eps,lab,holKet] using (matrix_units i j h l n m).1
  · exact (matrix_units i j h l n m).2

theorem letter_equivariant (i j:Fin 4) (h:i<j) (b:Bool) (v:V) :
    letter b (root i j v)=raising i j (letter b v) := by
  have lifted (c:Bool) (n m:ℕ) (l:Fin 4) :
      letter b (root i j (scalarKet c n m l))=raising i j (letter b (scalarKet c n m l)):=by
    rw [on_lift _ _ h]
    cases c
    · simp only [Bool.false_eq_true,if_false];by_cases e:l=j
      · subst l;simp only [if_pos rfl,letter_on];split_ifs <;> simp [generator_action] <;> simp_all [letter_on,slot]
      · rw [if_neg e,map_zero,letter_on];split_ifs <;> simp [generator_action,e]
    · simp only [if_true];by_cases e:l=i
      · subst l;simp only [if_pos rfl,map_neg,letter_on];split_ifs <;> simp [generator_action] <;> simp_all [letter_on,slot]
      · rw [if_neg e,map_zero,letter_on];split_ifs <;> simp [generator_action,e]
  have maps:(letter b).comp (root i j)=(raising i j).comp (letter b):=by
    apply op_ext;rintro ⟨n,m,s⟩;obtain ⟨c,l,rfl⟩:=all s
    have ht:=lifted c n m l
    simp only [scalarKet,map_smul] at ht
    have ne:((eps c l:ℤ):ℂ)≠0:=by
      have eq:=congrArg (fun t:ℤ=>(t:ℂ)) (eps_sq c l);push_cast at eq;intro z;rw [z,zero_mul] at eq;exact zero_ne_one eq
    exact smul_right_injective P ne ht
  exact LinearMap.congr_fun maps v

theorem equivariant (i j:Fin 4) (h:i<j) (w:List Bool) (v:Ket (Labels w)) :
    symbol w (onModel (composite w) i j v)=raising i j (symbol w v) := by
  suffices maps:(symbol w).comp (onModel (composite w) i j)=(raising i j).comp (symbol w) from LinearMap.congr_fun maps v
  induction w with
  | nil=>
    apply op_ext;rintro ⟨⟩
    change symbol [] (onModel (composite []) i j (ket (idx [])))=raising i j (symbol [] (ket (idx [])))
    rw [word_highest [] _ _ h,map_zero];simp [symbol,wordSymbol,raising,raiseOp]
  | cons b w ih=>
    apply op_ext;rintro ⟨x,y⟩;simp only [LinearMap.comp_apply]
    change symbol (b::w) (onModel (product SingletonParity.graded (composite w)) i j (ket (x,y)))=_
    rw [primitive,actual _ _ h,LinearMap.add_apply,map_add,←pure_ket x y]
    change symbol (b::w) (both (root i j) (1:Op (Labels w)) (pure _ _))+
      symbol (b::w) (both (1:Op (L S)) (onModel (composite w) i j) (pure _ _))=_
    rw [both_pure,both_pure,Module.End.one_apply,Module.End.one_apply,on_pure,on_pure,on_pure,leibniz,letter_equivariant _ _ h]
    have ht:=LinearMap.congr_fun (ih (ket y)) (ket y)
    rw [show symbol w (onModel (composite w) i j (ket y))=raising i j (symbol w (ket y)) from ht]

end AdS4CFT3.SingletonScalarSymbol
#print axioms AdS4CFT3.SingletonScalarSymbol.equivariant
