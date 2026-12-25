import AdS4CFT3.D4FluxRankTwoFirstCrossPurity

/-! # All nine threshold cross flows with their actual root masks

The two off-diagonal scalar populations and four independently
selected ordered-root factors are finite at onset. Both row/column
Gauss balances select exactly nine masks, including both
same-node root pairs, both cross-node root pairs, four mixed
scalar/root cases and the two opposite off-diagonal matter letters.
Diagonal occupations are recovered, not freely assigned. A color
with too little charge can eliminate a mask by making a diagonal
occupation negative. -/
namespace AdS4CFT3.D4FluxRankTwoNineCrossFlows
open D4FluxRankTwoGroundTransport (RootTerms Matter bit netL netR physical balanced lf rf)
open D4FluxRankTwoFirstCrossPurity (roots)
def masks:Bool×Bool×Bool×Bool≃RootTerms where
  toFun x:=⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩
  invFun r:=(r.lp,r.lm,r.rp,r.rm)
  left_inv _:=rfl
  right_inv _:=rfl
instance:Fintype RootTerms:=Fintype.ofEquiv _ masks
abbrev Raw:=RootTerms×Fin 3×Fin 3
def eligible (z:Raw):Prop:=roots z.1+z.2.1.val+z.2.2.val=2 ∧ netL z.1+netR z.1+z.2.1.val-z.2.2.val=0
instance (z:Raw):Decidable (eligible z):=by unfold eligible;infer_instance
abbrev Choice:={z:Raw//eligible z}
def nine:Fin 9→Raw:=![
  (⟨true,true,false,false⟩,0,0),(⟨false,false,true,true⟩,0,0),
  (⟨true,false,false,true⟩,0,0),(⟨false,true,true,false⟩,0,0),
  (⟨false,true,false,false⟩,1,0),(⟨false,false,false,true⟩,1,0),
  (⟨true,false,false,false⟩,0,1),(⟨false,false,true,false⟩,0,1),
  (⟨false,false,false,false⟩,1,1)]
theorem valid:∀i,eligible (nine i):=by decide
set_option maxRecDepth 10000 in
theorem listed:∀z:Raw,eligible z→∃i,nine i=z:=by decide
set_option maxRecDepth 10000 in
theorem separate:Function.Injective nine:=by decide
def present (i:Fin 9):Choice:=⟨nine i,valid i⟩
noncomputable def index:Fin 9≃Choice:=Equiv.ofBijective present
  ⟨fun _ _ e=>separate (congrArg Subtype.val e),fun z=>by obtain ⟨i,e⟩:=listed z.val z.property;exact ⟨i,Subtype.ext e⟩⟩
def leftShift (z:Raw):ℤ:= -netL z.1-z.2.1.val
def rightShift (z:Raw):ℤ:=netL z.1-z.2.2.val
def table (P Q:ℤ) (z:Raw):Matter:=⟨P+leftShift z,z.2.1.val,z.2.2.val,Q+rightShift z⟩
def gauss (P Q:ℤ) (r:RootTerms) (t:Matter):Prop:=
  t.a+t.b=P-netL r ∧ t.c+t.f=Q+netL r ∧ t.a+t.c=P+netR r ∧ t.b+t.f=Q-netR r
theorem localized (k s h:ℤ) (r:RootTerms) (t:Matter):
    balanced k s 0 h r t ↔ gauss (k*(s+h)) (k*s) r t := by simp [balanced,gauss,lf,rf]
theorem solves (P Q:ℤ) (z:Choice):gauss P Q z.val.1 (table P Q z.val) ∧
    roots z.val.1+(table P Q z.val).b+(table P Q z.val).c=2 := by
  have e:=z.property;unfold eligible at e;unfold gauss table leftShift rightShift;simp;omega
theorem from_onset {P Q:ℤ} {r:RootTerms} {t:Matter} (pos:physical t) (g:gauss P Q r t) (two:roots r+t.b+t.c=2):
    ∃z:Choice,z.val.1=r ∧ table P Q z.val=t := by
  obtain ⟨a,b,c,d⟩:=pos;obtain ⟨l₀,l₁,r₀,r₁⟩:=g
  have nr:0≤roots r:=by unfold roots;have a:=D4FluxRankTwoGroundTransport.bit_nonneg r.lp;have b:=D4FluxRankTwoGroundTransport.bit_nonneg r.lm;have c:=D4FluxRankTwoGroundTransport.bit_nonneg r.rp;have d:=D4FluxRankTwoGroundTransport.bit_nonneg r.rm;omega
  let B:Fin 3:=⟨t.b.toNat,by omega⟩;let C:Fin 3:=⟨t.c.toNat,by omega⟩
  have Bv:(B.val:ℤ)=t.b:=Int.toNat_of_nonneg b
  have Cv:(C.val:ℤ)=t.c:=Int.toNat_of_nonneg c
  refine ⟨⟨(r,B,C),by dsimp only [eligible];rw [Bv,Cv];omega⟩,rfl,?_⟩
  change Matter.mk (P+(-netL r-(B.val:ℤ))) (B.val:ℤ) (C.val:ℤ) (Q+(netL r-(C.val:ℤ)))=t
  have x:P+(-netL r-t.b)=t.a:=by omega
  have y:Q+(netL r-t.c)=t.f:=by omega
  rw [Bv,Cv,x,y]
theorem recover {P Q:ℤ} (z w:Choice) (r:z.val.1=w.val.1) (t:table P Q z.val=table P Q w.val):z=w := by
  have b:((z.val.2.1.val:ℤ))=w.val.2.1.val:=congrArg Matter.b t
  have c:((z.val.2.2.val:ℤ))=w.val.2.2.val:=congrArg Matter.c t
  apply Subtype.ext;apply Prod.ext r;apply Prod.ext
  · apply Fin.ext;exact_mod_cast b
  · apply Fin.ext;exact_mod_cast c
end AdS4CFT3.D4FluxRankTwoNineCrossFlows
#print axioms AdS4CFT3.D4FluxRankTwoNineCrossFlows.from_onset
