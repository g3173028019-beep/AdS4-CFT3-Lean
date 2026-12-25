import AdS4CFT3.SingletonAngularIsometry
import AdS4CFT3.OneSidedFischer
/-! Extremal angular cubic for arbitrary harmonic polarizations as a
matrix element of actual concatenation of free scalar tensor words.
The two incoming states need not have a traceless product. Only the
outgoing geometric test state is required to be harmonic. -/
noncomputable section
namespace AdS4CFT3.ExtremalScalarProduct
open SingletonKets SingletonScalarSymbol SingletonTensorStates KetTensor KetUnitary
open SingletonAngularIsometry SingletonScalarResolution ScalarFischerAdjoint
open ABJM MvPolynomial HarmonicFischer Gravity MeasureTheory HarmonicNorm
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false

def join : (u v:List Bool)→Labels u×Labels v≃Labels (u++v)
  | [],v=>{toFun:=Prod.snd,invFun:=fun z=>((),z),left_inv:=by rintro ⟨⟨⟩,z⟩;rfl,right_inv:=fun _=>rfl}
  | _::u,v=>(Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (join u v))

def concatenate (u v:List Bool) (x:Ket (Labels u)) (y:Ket (Labels v)):Ket (Labels (u++v)):=
  Finsupp.domLCongr (R:=ℂ) (join u v) (pure x y)

theorem joins (u v:List Bool) (x:Labels u) (y:Labels v): wordSymbol (u++v) (join u v (x,y))=wordSymbol u x*wordSymbol v y:=by
  induction u with
  | nil=>change wordSymbol v y=1*wordSymbol v y;rw [one_mul]
  | cons t u ih=>
    change singleSymbol t x.1*wordSymbol (u++v) (join u v (x.2,y))=(singleSymbol t x.1*wordSymbol u x.2)*wordSymbol v y
    rw [ih,mul_assoc]

theorem product_symbol (u v:List Bool) (x:Ket (Labels u)) (y:Ket (Labels v)):
    symbol (u++v) (concatenate u v x y)=symbol u x*symbol v y:=by
  have base (i:Labels u) (j:Labels v):
      symbol (u++v) (concatenate u v (ket i) (ket j))=symbol u (ket i)*symbol v (ket j):=by
    rw [concatenate,pure_ket];change symbol (u++v) (Finsupp.domLCongr (join u v) (Finsupp.single (i,j) 1))=_
    rw [Finsupp.domLCongr_single];change symbol (u++v) (ket _)=_;simp only [symbol,fromKet_apply];exact joins u v i j
  have half (i:Labels u) (y:Ket (Labels v)):symbol (u++v) (concatenate u v (ket i) y)=symbol u (ket i)*symbol v y:=by
    induction y using Finsupp.induction_linear with
    | zero=>simp [concatenate]
    | add f g hf hg=>simp only [concatenate,pure_add_r,map_add] at *;rw [hf,hg,mul_add]
    | single j c=>rw [single_as];unfold concatenate at *;rw [pure_smul_r,map_smul,map_smul,map_smul,base,mul_smul_comm]
  induction x using Finsupp.induction_linear with
  | zero=>simp [concatenate]
  | add f g hf hg=>simp only [concatenate,pure_add_l,map_add] at *;rw [hf,hg,add_mul]
  | single i c=>rw [single_as];unfold concatenate at *;rw [pure_smul_l,map_smul,map_smul,map_smul,half,smul_mul_assoc]

def target (u:List Bool) (p:MixedPolynomial):Ket (Labels u):=(mult u:ℂ)⁻¹ • raw u p
theorem target_pair (u v:List Bool) (x:Ket (Labels u)) (y:Ket (Labels v)) (r:MixedPolynomial):
    (mult (u++v):ℂ)*pair (target (u++v) r) (concatenate u v x y)=form r (symbol u x*symbol v y):=by
  rw [target,pair_smul_left,adjoint,product_symbol,map_inv₀,map_natCast,←mul_assoc,mul_inv_cancel₀,one_mul]
  exact_mod_cast (show mult (u++v)≠0 from Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))

theorem factor (a b c d:ℕ):mult (word a b++word c d)=(a+c).factorial*(b+d).factorial:=by
  simp [mult,word,List.count_replicate]

theorem angular {k a b c d:ℕ} [NeZero k] (p:invariantBiforms k a b) (q:invariantBiforms k c d)
    (r:invariantBiforms k (a+c) (b+d)):
    (∫ x,mixedLensRestriction k a b p x*mixedLensRestriction k c d q x*conj (mixedLensRestriction k (a+c) (b+d) r x) ∂lensProbability k)=
    6/((a+c+(b+d)+3).factorial:ℂ)*form r.val.val.val (p.val.val.val*q.val.val.val):=by
  let Lp:=mixedLensRestriction k a b p
  let Lq:=mixedLensRestriction k c d q
  let Lr:=mixedLensRestriction k (a+c) (b+d) r
  rw [probability_pullback k (fun x=>Lp x*Lq x*conj (Lr x)) (((mixedRestriction_measurable p).mul
    (mixedRestriction_measurable q)).mul (Complex.continuous_conj.measurable.comp (mixedRestriction_measurable r)))]
  change sphereMean (fun s:SevenSphere=>mixedEval (fun i=>s.val i) p.val.val.val*mixedEval (fun i=>s.val i) q.val.val.val*
    conj (mixedEval (fun i=>s.val i) r.val.val.val))=_
  have g:gram (p.val.val.val*q.val.val.val) r.val.val.val=sphereMean (fun s:SevenSphere=>
      mixedEval (fun i=>s.val i) p.val.val.val*mixedEval (fun i=>s.val i) q.val.val.val*conj (mixedEval (fun i=>s.val i) r.val.val.val)):=by
    rw [gram,←AngularPizzetti.integral];apply congrArg sphereMean;funext s
    rw [←HarmonicAdjoint.eval_sharp];simp [mixedEval]
  rw [←g]
  have hn:(p.val.val.val*q.val.val.val).IsHomogeneous (a+c+(b+d)):=by
    convert (biform_homogeneous p.val.val.property).mul (biform_homogeneous q.val.val.property) using 1 <;> omega
  have h:=OneSidedFischer.top _ _ _ hn (biform_homogeneous r.val.val.property) r.val.property
  have nz:((a+c+(b+d)+3).factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero _
  field_simp;linear_combination h

/-- Projected free scalar product versus actual extremal KK angular
vertex, including every trace channel present in the unprojected product. -/
theorem free_product {k a b c d:ℕ} [NeZero k] (p:invariantBiforms k a b) (q:invariantBiforms k c d)
    (r:invariantBiforms k (a+c) (b+d)):
    (∫ x,mixedLensRestriction k a b p x*mixedLensRestriction k c d q x*conj (mixedLensRestriction k (a+c) (b+d) r x) ∂lensProbability k)=
      (6*((a+c).factorial:ℂ)*(b+d).factorial/(a+c+(b+d)+3).factorial)*
      inner ℂ (toDomain _ (target (word a b++word c d) r.val.val.val))
        (toDomain _ (concatenate (word a b) (word c d) (representative p).val (representative q).val)):=by
  rw [angular,inner_image]
  have h:=target_pair (word a b) (word c d) (representative p).val (representative q).val r.val.val.val
  change _=form _ (symbol (word a b) (lift a b p.val.val.val)*symbol (word c d) (lift c d q.val.val.val)) at h
  rw [section_symbol _ _ p.val.val.property,section_symbol _ _ q.val.val.property,factor,Nat.cast_mul] at h
  rw [←h];ring

end AdS4CFT3.ExtremalScalarProduct
#print axioms AdS4CFT3.ExtremalScalarProduct.free_product

