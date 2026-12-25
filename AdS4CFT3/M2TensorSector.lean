import AdS4CFT3.M2CenterWeyl
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Basic
/-! # Exact tested algebra of the two-M2 protected mirror matrix sector
All tensor products here are algebraic; there is no completion, positivity,
finite dimensionality, or claim about untested microscopic local operators. -/
namespace AdS4CFT3.M2TensorSector
noncomputable section
open scoped TensorProduct BigOperators
open M2CenterWeyl (Op)
open MesonPolarization (Spinor)
section Duality
variable {U V:Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
def sliceL (f:U→ₗ[ℝ]ℝ):U⊗[ℝ]V→ₗ[ℝ]V:=
  (TensorProduct.lid ℝ V).toLinearMap.comp (f.rTensor V)
def sliceR (g:V→ₗ[ℝ]ℝ):U⊗[ℝ]V→ₗ[ℝ]U:=
  (TensorProduct.rid ℝ U).toLinearMap.comp (g.lTensor U)
lemma left_pure (f:U→ₗ[ℝ]ℝ) (u:U) (v:V):sliceL f (u⊗ₜ[ℝ]v)=f u • v:=by simp [sliceL]
lemma right_pure (g:V→ₗ[ℝ]ℝ) (u:U) (v:V):sliceR g (u⊗ₜ[ℝ]v)=g v • u:=by simp [sliceR]
lemma switch (f:U→ₗ[ℝ]ℝ) (g:V→ₗ[ℝ]ℝ) (x:U⊗[ℝ]V):f (sliceR g x)=g (sliceL f x):=by
  induction x using TensorProduct.induction_on with
  | zero=>simp
  | tmul u v=>simp [left_pure,right_pure,mul_comm]
  | add x y hx hy=>simp [hx,hy]
/-- Point-separating families of tests in the factors separate the algebraic
tensor product, including infinite-dimensional factors. -/
theorem separated_tensor {I J:Type*} (F:I→U→ₗ[ℝ]ℝ) (G:J→V→ₗ[ℝ]ℝ)
    (hf:∀u:U,(∀i,F i u=0)→u=0) (hg:∀v:V,(∀j,G j v=0)→v=0)
    (x:U⊗[ℝ]V) (h:∀i j,F i (sliceR (G j) x)=0):x=0:=by
  classical
  have right0 (j:J):sliceR (G j) x=0:=hf _ (fun i=>h i j)
  have left0 (f:U→ₗ[ℝ]ℝ):sliceL f x=0:=by
    apply hg;intro j;rw [←switch,right0,map_zero]
  let b:=Module.Free.chooseBasis ℝ U
  apply (TensorProduct.equivFinsuppOfBasisLeft (N:=V) b).injective
  rw [map_zero];ext i
  rw [TensorProduct.equivFinsuppOfBasisLeft_apply]
  exact left0 (b.coord i)
end Duality
abbrev A:=M2CenterWeyl.algebra 1
abbrev B:=MesonShiftTrace.physical 0
abbrev T:=A⊗[ℝ]B
def ta:A→ₗ[ℝ]ℝ:=(MvPolynomial.aeval (fun _:Fin 2=>(0:ℝ))).toLinearMap.comp (M2CenterWeyl.symbol 1)
lemma ta_eq (a:A):ta a=M2CenterWeyl.tr (a:Op):=by simp [ta,M2CenterWeyl.tr,M2CenterWeyl.symbol]
abbrev tb:=MesonExtremalOPE.tr 0
def trace:T→ₗ[ℝ]ℝ:=tb.comp (sliceL (U:=A) (V:=B) ta)
lemma trace_pure (a:A) (b:B):trace (a⊗ₜ[ℝ]b)=ta a*tb b:=by simp [trace,left_pure]
def testA (a:A):A→ₗ[ℝ]ℝ:=ta.comp (LinearMap.mulLeft ℝ a)
def testB (b:B):B→ₗ[ℝ]ℝ:=tb.comp (LinearMap.mulLeft ℝ b)
lemma trace_pair (a:A) (b:B) (x:T):
    trace ((a⊗ₜ[ℝ]b)*x)=testA a (sliceR (U:=A) (V:=B) (testB b) x):=by
  induction x using TensorProduct.induction_on with
  | zero=>simp
  | tmul c d=>
    rw [Algebra.TensorProduct.tmul_mul_tmul,trace_pure,right_pure,map_smul]
    change ta (a*c)*tb (b*d)=tb (b*d)*ta (a*c);ring
  | add x y hx hy=>simp [mul_add,hx,hy]
theorem tensor_faithful (x:T) (h:∀a:A,∀b:B,trace ((a⊗ₜ[ℝ]b)*x)=0):x=0:=by
  refine separated_tensor (U:=A) (V:=B) testA testB ?_ ?_ x ?_
  · intro a ha;apply Subtype.ext;apply M2CenterWeyl.trace_faithful a.property;intro op hop
    simpa only [testA,LinearMap.comp_apply,LinearMap.mulLeft_apply,ta_eq,Subalgebra.coe_mul] using ha ⟨op,hop⟩
  · intro b hb;apply M2TraceRadical.physical_faithful;intro c
    rw [(MesonShiftTrace.model 0).cyclic];exact hb c
  · intro a b;rw [←trace_pair,h]
abbrev Letter:=Spinor⊕Spinor
abbrev Words:=MonoidAlgebra ℝ (FreeMonoid Letter)
def incA:A→ₐ[ℝ]T:=Algebra.TensorProduct.includeLeft
def incB:B→ₐ[ℝ]T:=Algebra.TensorProduct.includeRight
def letter : Letter→T :=Sum.elim (fun p=>incA (M2CenterWeyl.gen p)) (fun p=>incB (MesonPolarization.wave 0 p))
def rawWord (w:List Letter):T:=(w.map letter).prod
def freeWord:FreeMonoid Letter→*T where
  toFun w:=rawWord w.toList
  map_one':=rfl
  map_mul' w v:=by simp [rawWord,FreeMonoid.toList_mul]
def run:Words→ₐ[ℝ]T:=MonoidAlgebra.lift ℝ T (FreeMonoid Letter) freeWord
def single (s:Letter):Words:=MonoidAlgebra.single (FreeMonoid.of s) 1
lemma run_single (s:Letter):run (single s)=letter s:=by
  rw [run,single,MonoidAlgebra.lift_single,one_smul];change rawWord [s]=_;simp [rawWord]
lemma letter_in (s:Letter):letter s∈run.range:=⟨single s,run_single s⟩
lemma left_in (a:A):incA a∈run.range:=by
  obtain ⟨a,ha⟩:=a
  induction ha using Algebra.adjoin_induction with
  | mem x hx=>obtain ⟨p,rfl⟩:=hx;exact letter_in (.inl p)
  | algebraMap r=>
    change incA (algebraMap ℝ A r)∈_;rw [incA.commutes];exact run.range.algebraMap_mem r
  | add x y px py hx hy=>
    rw [show (⟨x+y,(M2CenterWeyl.algebra 1).add_mem px py⟩:A)=(⟨x,px⟩:A)+⟨y,py⟩ by apply Subtype.ext;rfl,map_add];exact run.range.add_mem hx hy
  | mul x y px py hx hy=>
    rw [show (⟨x*y,(M2CenterWeyl.algebra 1).mul_mem px py⟩:A)=(⟨x,px⟩:A)*⟨y,py⟩ by apply Subtype.ext;rfl,map_mul];exact run.range.mul_mem hx hy
lemma right_word_in (w:List Spinor):incB (MesonPolarization.ordered 0 w)∈run.range:=by
  induction w with
  | nil=>simp [MesonPolarization.ordered]
  | cons a w ih=>
    change incB (MesonPolarization.wave 0 a*MesonPolarization.ordered 0 w)∈_
    rw [map_mul];exact run.range.mul_mem (letter_in (.inr a)) ih
lemma right_in (b:B):incB b∈run.range:=by
  obtain ⟨u,rfl⟩:=M2TraceRadical.run_surjective b
  simp only [M2TraceRadical.runWords,MonoidAlgebra.lift_apply,Finsupp.sum,map_sum,map_smul]
  apply run.range.sum_mem;intro i _;exact run.range.smul_mem (right_word_in i.toList) _
theorem run_surjective:Function.Surjective run:=by
  intro x;change x∈run.range
  induction x using TensorProduct.induction_on with
  | zero=>exact run.range.zero_mem
  | add a b ha hb=>exact run.range.add_mem ha hb
  | tmul a b=>
    have h:=run.range.mul_mem (left_in a) (right_in b)
    change (a⊗ₜ[ℝ](1:B))*((1:A)⊗ₜ[ℝ]b)∈run.range at h
    simpa only [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul] using h

def cword (w:List Spinor):A:=(w.map M2CenterWeyl.gen).prod
lemma cword_val (w:List Spinor):(cword w:Op)=M2CenterWeyl.wordOp id w:=by
  induction w with
  | nil=>rfl
  | cons a w ih=>
    change M2CenterWeyl.side 1 a*(cword w:Op)=M2CenterWeyl.side 1 a*M2CenterWeyl.wordOp id w;rw [ih]
lemma split_word (w:List Letter):rawWord w=
    cword (w.filterMap Sum.getLeft?)⊗ₜ[ℝ]MesonPolarization.ordered 0 (w.filterMap Sum.getRight?):=by
  induction w with
  | nil=>rfl
  | cons a w ih=>
    change letter a*rawWord w=_;rw [ih];cases a with
    | inl p=>
      change ((M2CenterWeyl.gen p)⊗ₜ[ℝ](1:B))*_=(M2CenterWeyl.gen p*cword _)⊗ₜ[ℝ]_
      rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul];rfl
    | inr p=>
      change ((1:A)⊗ₜ[ℝ]MesonPolarization.wave 0 p)*_=_⊗ₜ[ℝ](MesonPolarization.wave 0 p*_)
      rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul];rfl
lemma sorted_times {n:ℕ} (w:List (Fin n)) (hw:w.Pairwise (·≤·)):M2CenterWeyl.times w=w:=by
  let g:Fin n→Multiplicative (Multiset (Fin n)):=fun a=>Multiplicative.ofAdd {a}
  have fold (s:List (Fin n)):(s.map g).prod=Multiplicative.ofAdd (s:Multiset (Fin n)):=by
    induction s with
    | nil=>rfl
    | cons a s ih=>rw [List.map_cons,List.prod_cons,ih];rfl
  apply List.Perm.eq_of_pairwise' (M2CenterWeyl.time_sorted _) hw
  apply Multiset.coe_eq_coe.mp
  exact congrArg Multiplicative.toAdd ((fold _).symm.trans ((M2CenterFactor.inventory_prod w g).trans (fold _)))
def spin:Letter→Spinor:=Sum.elim id id
def cs {I:Type*} (q:I→Letter) (l:List I):List I:=l.filter (fun i=>(q i).isLeft)
def rs {I:Type*} (q:I→Letter) (l:List I):List I:=l.filter (fun i=>(q i).isRight)
lemma select_c {I:Type*} (q:I→Letter) (l:List I):((cs q l).map (spin ∘ q))=(l.map q).filterMap Sum.getLeft?:=by
  induction l with
  | nil=>rfl
  | cons a l ih=>cases ha:q a <;> simp [cs,List.filter_cons,List.filterMap_cons,Sum.getLeft?,Sum.getRight?,ha,Function.comp_def,spin] at * <;> assumption
lemma select_r {I:Type*} (q:I→Letter) (l:List I):((rs q l).map (spin ∘ q))=(l.map q).filterMap Sum.getRight?:=by
  induction l with
  | nil=>rfl
  | cons a l ih=>cases ha:q a <;> simp [rs,List.filter_cons,List.filterMap_cons,Sum.getLeft?,Sum.getRight?,ha,Function.comp_def,spin] at * <;> assumption
def cslots (w:List Letter):=cs w.get (List.finRange w.length)
def rslots (w:List Letter):=rs w.get (List.finRange w.length)
def labels (w:List Letter):=spin ∘ w.get
lemma selectC (w:List Letter):(cslots w).map (labels w)=w.filterMap Sum.getLeft?:=by
  simpa [cslots,labels,List.map_get_finRange] using select_c w.get (List.finRange w.length)
lemma selectR (w:List Letter):(rslots w).map (labels w)=w.filterMap Sum.getRight?:=by
  simpa [rslots,labels,List.map_get_finRange] using select_r w.get (List.finRange w.length)
lemma csorted (w:List Letter):(cslots w).Pairwise (·≤·):=
  ((List.sortedLT_finRange w.length).pairwise.imp (fun h=>le_of_lt h)).filter (fun i=>(w.get i).isLeft)
lemma rsorted (w:List Letter):(rslots w).Pairwise (·≤·):=
  ((List.sortedLT_finRange w.length).pairwise.imp (fun h=>le_of_lt h)).filter (fun i=>(w.get i).isRight)
/-- Chronologically place the two kinds of insertions on the same protected circle,
apply the actual joint mirror Wick operator and integrate the real spectral gap.
Relative insertions are T/4 in the abstract generator convention. -/
def reading (w:List Letter):ℝ:=M2CenterFactor.mixed (labels w) (cslots w) (rslots w) /4^(rslots w).length
lemma reading_eq (w:List Letter):reading w=trace (rawWord w):=by
  rw [reading,M2CenterFactor.mixed_factor,M2CenterWeyl.ordered_center _ _ (csorted w),M2CenterFactor.obs_algebra,
    ←show M2CenterWeyl.times (rslots w)=M2OrderedChannels.lab (M2CenterFactor.inventory (rslots w)) from rfl,
    sorted_times _ (rsorted w),selectR,split_word,trace_pure,ta_eq,cword_val]
  have wc:M2CenterWeyl.wordOp (labels w) (cslots w)=M2CenterWeyl.wordOp id (w.filterMap Sum.getLeft?):=by
    rw [←selectC];simp [M2CenterWeyl.wordOp,List.map_map,Function.comp_def]
  rw [M2CenterWeyl.value,wc];field_simp
def micro (x:Words):ℝ:=x.coeff.sum (fun w a=>a*reading w.toList)
theorem actual_equals_trace (x:Words):micro x=trace (run x):=by
  simp only [micro,reading_eq,run,MonoidAlgebra.lift_apply,Finsupp.sum,map_sum,map_smul,smul_eq_mul];rfl
def Null (x:Words):Prop:=∀y:Words,micro (y*x)=0
lemma null_iff (x:Words):Null x ↔ run x=0:=by
  constructor
  · intro hx;apply tensor_faithful;intro a b
    obtain ⟨y,hy⟩:=run_surjective (a⊗ₜ[ℝ]b)
    have h:=hx y;rw [actual_equals_trace,map_mul,hy] at h;exact h
  · intro hx y;rw [actual_equals_trace,map_mul,hx,mul_zero,map_zero]
def nullIdeal:Ideal Words:=(RingHom.ker run.toRingHom).copy {x | Null x} (Set.ext fun x=>null_iff x)
lemma null_ker:nullIdeal=RingHom.ker run.toRingHom:=SetLike.ext (fun x=>null_iff x)
instance :nullIdeal.IsTwoSided:=by rw [null_ker];infer_instance
/-- The full operational null algebra of the localized two-M2 trace sector,
as tested by all microscopic ordered insertions, including the restored free
center, is the ordinary algebraic tensor product Weyl ⊗ Casimir(-1). -/
def microscopicQuotient:(Words ⧸ nullIdeal)≃ₐ[ℝ]T:=
  (Ideal.quotientEquivAlgOfEq ℝ null_ker).trans (Ideal.quotientKerAlgEquivOfSurjective (f:=run) run_surjective)
@[simp] theorem microscopicQuotient_mk (w:Words):
    microscopicQuotient (Ideal.Quotient.mk nullIdeal w)=run w:=by
  change Ideal.quotientKerAlgEquivOfSurjective (f:=run) run_surjective
    (Ideal.quotientEquivAlgOfEq ℝ null_ker (Ideal.Quotient.mk nullIdeal w))=_
  rw [Ideal.quotientEquivAlgOfEq_mk];rfl
theorem center_twist (p:Spinor) (x:T):trace (x*incA (M2CenterWeyl.gen p))=
    -trace (incA (M2CenterWeyl.gen p)*x):=by
  induction x using TensorProduct.induction_on with
  | zero=>simp
  | add x y hx hy=>rw [add_mul,mul_add,map_add trace,map_add trace,hx,hy] <;> abel
  | tmul a b=>
    change trace ((a⊗ₜ[ℝ]b)*(M2CenterWeyl.gen p⊗ₜ[ℝ](1:B)))= -trace ((M2CenterWeyl.gen p⊗ₜ[ℝ](1:B))*(a⊗ₜ[ℝ]b))
    rw [Algebra.TensorProduct.tmul_mul_tmul,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul,trace_pure,trace_pure,ta_eq,ta_eq]
    change M2CenterWeyl.tr ((a:Op)*M2CenterWeyl.side 1 p)*tb b= -(M2CenterWeyl.tr (M2CenterWeyl.side 1 p*(a:Op))*tb b)
    rw [M2CenterWeyl.tr_twisted 1 p a.property,neg_mul]
theorem relative_cyclic (v:B) (x:T):trace (x*incB v)=trace (incB v*x):=by
  induction x using TensorProduct.induction_on with
  | zero=>simp
  | add x y hx hy=>rw [add_mul,mul_add,map_add trace,map_add trace,hx,hy] <;> abel
  | tmul a b=>
    change trace ((a⊗ₜ[ℝ]b)*((1:A)⊗ₜ[ℝ]v))=trace (((1:A)⊗ₜ[ℝ]v)*(a⊗ₜ[ℝ]b))
    rw [Algebra.TensorProduct.tmul_mul_tmul,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul,trace_pure,trace_pure,(MesonShiftTrace.model 0).cyclic]
theorem actual_cyclicity (p:Spinor) (w:Words):
    micro (w*single (.inl p))= -micro (single (.inl p)*w) ∧
    micro (w*single (.inr p))=micro (single (.inr p)*w):=by
  simp only [actual_equals_trace,map_mul run,run_single];exact ⟨center_twist _ _,relative_cyclic _ _⟩
section MicroscopicGenerators
open M2FullTraces (Whole u t raw v color)
open MvPolynomial
variable {n:ℕ}
lemma scalar_unit : (2:Whole n)*(C v)^2=1:=by
  rw [←map_ofNat C 2,←map_pow,←map_mul,M2FullTraces.v_sq];norm_num
lemma trace_one (i:Fin n):(raw i).trace=2*C v*u i:=by
  obtain ⟨h₀,h₁,_⟩:=M2FullTraces.raw_entries i
  rw [Matrix.trace_fin_two,h₀,h₁];ring
/-- Both abstract generators are themselves original full trace observables:
u=tr X/√2 and T=tr X²−(tr X/√2)². Thus restoring the center does not introduce
an unobservable generator by hand. -/
theorem extract_generators (i:Fin n):
    C v*(raw i).trace=u i ∧
    ((raw i)^2).trace-(C v*(raw i).trace)^2=t i:=by
  have hu:C v*(raw i).trace=u i:=by
    rw [trace_one];linear_combination u i*scalar_unit (n:=n)
  refine ⟨hu,?_⟩;rw [hu]
  obtain ⟨h₀,h₁,h₂,h₃⟩:=M2FullTraces.raw_entries i
  simp only [pow_two,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,h₀,h₁,h₂,h₃]
  have ht:t i=color i 0^2+2*color i 1*color i 2:=by
    simp [M2FullTraces.t,M2FullTraces.color,M2OrderedChannels.site,M2CenterFactor.R,map_ofNat]
  rw [ht]
  linear_combination ((u i)^2+(color i 0)^2)*scalar_unit (n:=n)
end MicroscopicGenerators
#print axioms extract_generators
#print axioms actual_cyclicity
#print axioms microscopicQuotient_mk
#print axioms tensor_faithful
end
end AdS4CFT3.M2TensorSector
