import AdS4CFT3.LensSpinorCoefficientCount
/-! Evaluated signed Hopf character formula for the lens spinor
polynomial multiplicities, with binomial factors for all four flavors. -/
noncomputable section
namespace AdS4CFT3.LensSpinorBands
open ABJM HopfClifford MonogenicMultiplicity SpinorWeightCoordinates LensSpinorCoefficientCount

def bandTest (k:ℕ) (t:ℤ) (d:ℕ) (s:State) (a:ℕ):Prop:=(k:ℤ)∣((a:ℤ)-(d-a:ℕ))-(t+weight s)
instance (k:ℕ) (t:ℤ) (d:ℕ) (s:State) (a:ℕ):Decidable (bandTest k t d s a):=inferInstanceAs (Decidable ((k:ℤ)∣((a:ℤ)-(d-a:ℕ))-(t+weight s)))
abbrev Band (k:ℕ) (t:ℤ) (d:ℕ) (b:Bool):={z:Weyl b×Fin (d+1) // bandTest k t d z.1.val z.2.val}
abbrev BExp (a c:ℕ):={e:Exp // Finsupp.weight biWeight e=(a,c)}
instance (a c:ℕ):Fintype (BExp a c):=Fintype.ofEquiv _ (biExponentEquiv a c).symm

def left {d:ℕ} (e:Deg d):Fin (d+1):=⟨(Finsupp.weight biWeight e.val).1,by have h:=(biweight_total e.val).trans e.property;omega⟩
theorem pieces {d:ℕ} (e:Deg d):Finsupp.weight biWeight e.val=((left e).val,d-(left e).val):=by
  apply Prod.ext
  · rfl
  change (Finsupp.weight biWeight e.val).2=d-(Finsupp.weight biWeight e.val).1
  have h:=(biweight_total e.val).trans e.property;omega

def groupOf {k:ℕ} {t:ℤ} {d:ℕ} {b:Bool} (x:Index k t d b):Band k t d b:=by
  refine ⟨(x.val.1,left x.val.2),?_⟩
  have h:=x.property;rw [charge,pieces] at h;exact h

def formIndex {k:ℕ} {t:ℤ} {d:ℕ} {b:Bool} (j:Band k t d b) (e:BExp j.val.2.val (d-j.val.2.val)):Index k t d b:=by
  have de:e.val.degree=d:=by rw [←biweight_total,e.property];exact Nat.add_sub_of_le (Nat.le_of_lt_succ j.val.2.isLt)
  refine ⟨(j.val.1,⟨e.val,de⟩),?_⟩;rw [charge,e.property];exact j.property

theorem form_group {k:ℕ} {t:ℤ} {d:ℕ} {b:Bool} (j:Band k t d b) (e:BExp j.val.2.val (d-j.val.2.val)):
    groupOf (formIndex j e)=j:=by
  apply Subtype.ext;apply Prod.ext
  · rfl
  · apply Fin.ext;exact congrArg Prod.fst e.property

def fiberEquiv {k:ℕ} {t:ℤ} {d:ℕ} {b:Bool} (j:Band k t d b):
    {x:Index k t d b // groupOf x=j}≃BExp j.val.2.val (d-j.val.2.val) where
  toFun x:=⟨x.val.val.2.val,by
    have h:=congrArg (fun z:Band k t d b=>z.val.2.val) x.property
    change (left x.val.val.2).val=j.val.2.val at h;rw [pieces,h]⟩
  invFun e:=⟨formIndex j e,form_group j e⟩
  left_inv x:=by
    apply Subtype.ext;apply Subtype.ext;apply Prod.ext
    · exact (congrArg (fun z:Band k t d b=>z.val.1) x.property).symm
    · apply Subtype.ext;rfl
  right_inv _:=rfl

theorem bcount (a c:ℕ):Fintype.card (BExp a c)=(a+3).choose 3*(c+3).choose 3:=by
  let e:BExp a c≃Sym (Fin 4) a×Sym (Fin 4) c:=biExponentEquiv a c
  rw [Fintype.card_congr e,Fintype.card_prod]
  have sym (n:ℕ):Fintype.card (Sym (Fin 4) n)=(n+3).choose 3:=by
    rw [Sym.card_sym_eq_choose,Fintype.card_fin,show 4+n-1=n+3 by omega]
    simpa using (Nat.choose_symm (n:=n+3) (k:=n) (by omega)).symm
  rw [sym,sym]

def shellCount (k:ℕ) (t:ℤ) (d:ℕ) (b:Bool):ℕ:=
  ∑ j:Band k t d b,(j.val.2.val+3).choose 3*(d-j.val.2.val+3).choose 3
theorem closed (k:ℕ) (t:ℤ) (d:ℕ) (b:Bool):Fintype.card (Index k t d b)=shellCount k t d b:=by
  have e:=Fintype.card_congr (Equiv.sigmaFiberEquiv (groupOf (k:=k) (t:=t) (d:=d) (b:=b)))
  rw [Fintype.card_sigma] at e;rw [←e];unfold shellCount;apply Finset.sum_congr rfl;intro j _
  rw [Fintype.card_congr (fiberEquiv j),bcount]

theorem lens_multiplicities (k:ℕ) [NeZero k] (t:ℤ) (b:Bool):
    Module.finrank ℂ (SpinorChargedPrimitive.modes k t 0 b)=shellCount k t 0 b ∧
    ∀d:ℕ,Module.finrank ℂ (SpinorChargedPrimitive.modes k t (d+1) b)=shellCount k t (d+1) b-shellCount k t d (!b):=by
  refine ⟨(ground k t b).trans (closed k t 0 b),fun d=>?_⟩;rw [positive,closed,closed]

end AdS4CFT3.LensSpinorBands
#print axioms AdS4CFT3.LensSpinorBands.lens_multiplicities

