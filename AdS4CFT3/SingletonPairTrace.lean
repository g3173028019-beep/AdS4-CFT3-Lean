import AdS4CFT3.SingletonScalarRange
/-! Independent flavor-pair contraction of free scalar constituent
words. Sum one elementary holomorphic/dual Kronecker contraction over
all positions, multiplying the remaining letters. It equals mixedTrace
of the scalar symbol, so tracelessness need not be imposed only on the
bulk side. -/
noncomputable section
namespace AdS4CFT3.SingletonPairTrace
open SingletonKets SingletonBosons SingletonFermions SingletonTensorStates SingletonScalarSymbol
open GradedKetModel ABJM MvPolynomial

def color (b:Bool) (x:L S) (j:Fin 4):ℂ:=if x.1=0∧x.2.1=0∧x.2.2=lab b j then eps b j else 0

theorem normal (b:Bool) (x:L S):singleSymbol b x=∑ j:Fin 4,(color b x j) • X (slot b j) := by
  by_cases hn:x.1=0 <;> by_cases hm:x.2.1=0 <;>
    simp [singleSymbol,color,hn,hm,ite_smul]

theorem slot_inj : ∀ b t:Bool,∀ i j:Fin 4,slot b i=slot t j ↔ b=t ∧ i=j:=by decide

theorem slot_derivative (b t:Bool) (x:L S) (j:Fin 4) : pderiv (slot t j) (singleSymbol b x)=
    if b=t then C (color b x j) else 0 := by
  rw [normal,map_sum];by_cases e:b=t
  · subst t;rw [if_pos rfl,Finset.sum_eq_single j]
    · simp [MvPolynomial.smul_eq_C_mul,Pi.single_apply]
    · intro l _ ne;have z:slot b j≠slot b l:=fun eq=>ne ((slot_inj _ _ _ _).mp eq).2.symm
      simp [MvPolynomial.smul_eq_C_mul,Pi.single_apply,z,Ne.symm z]
    · simp
  · rw [if_neg e];apply Finset.sum_eq_zero;intro l _
    have z:slot t j≠slot b l:=fun eq=>e ((slot_inj _ _ _ _).mp eq).1.symm
    simp [MvPolynomial.smul_eq_C_mul,Pi.single_apply,z,Ne.symm z]

def remove (t:Bool) (j:Fin 4) : (w:List Bool)→Labels w→P
  | [],_=>0
  | b::w,x=>(if b=t then color b x.1 j • wordSymbol w x.2 else 0)+singleSymbol b x.1*remove t j w x.2

theorem differentiation (t:Bool) (j:Fin 4) (w:List Bool) (x:Labels w) :
    pderiv (slot t j) (wordSymbol w x)=remove t j w x := by
  induction w with
  | nil=>simp [wordSymbol,remove]
  | cons b w ih=>
    rw [wordSymbol,pderiv_mul,slot_derivative,ih,remove];by_cases e:b=t <;>
      simp [e,smul_eq_mul,MvPolynomial.smul_eq_C_mul] <;> ring

def contract : (w:List Bool)→Labels w→P
  | [],_=>0
  | b::w,x=>singleSymbol b x.1*contract w x.2+∑ j:Fin 4,color b x.1 j • remove (!b) j w x.2

theorem product_trace (b:Bool) (x:L S) (f:P) : mixedTrace (singleSymbol b x*f)=
    singleSymbol b x*mixedTrace f+∑ j:Fin 4,color b x j • pderiv (slot (!b) j) f := by
  rw [mixedTrace_apply,mixedTrace_apply,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro j _
  cases b
  · have H:pderiv (.inl j) (singleSymbol false x)=C (color false x j):=slot_derivative false false _ _
    have K:pderiv (.inr j) (singleSymbol false x)=0:=slot_derivative false true _ _
    simp [pderiv_mul,smul_eq_mul,H,K,slot,MvPolynomial.smul_eq_C_mul] <;> ring
  · have H:pderiv (.inl j) (singleSymbol true x)=0:=slot_derivative true false _ _
    have K:pderiv (.inr j) (singleSymbol true x)=C (color true x j):=slot_derivative true true _ _
    simp [pderiv_mul,smul_eq_mul,H,K,slot,MvPolynomial.smul_eq_C_mul] <;> ring

theorem trace_word (w:List Bool) (x:Labels w) : mixedTrace (wordSymbol w x)=contract w x:=by
  induction w with
  | nil=>simp [wordSymbol,contract,mixedTrace_apply]
  | cons b w ih=>rw [wordSymbol,product_trace,ih,contract];simp only [differentiation]

def freeTrace (w:List Bool):Ket (Labels w)→ₗ[ℂ]P:=fromKet (contract w)
theorem trace_intertwiner (w:List Bool) : mixedTrace.comp (symbol w)=freeTrace w := by
  apply op_ext;intro x;simp [symbol,freeTrace,trace_word]

end AdS4CFT3.SingletonPairTrace
#print axioms AdS4CFT3.SingletonPairTrace.trace_intertwiner
