import AdS4CFT3.HarmonicNorm
/-! Conjugation on the real locus of the independent complex variables
(z,w) exchanges the variables and conjugates coefficients. The resulting
product trace of two harmonics is a sum of their gradient products. -/
noncomputable section
namespace AdS4CFT3.HarmonicAdjoint
open ABJM MvPolynomial
open scoped ComplexConjugate
abbrev P:=MixedPolynomial
abbrev exchange:MixedIndex≃MixedIndex:=Equiv.sumComm _ _
def sharp:P→+*P:=(rename exchange).toRingHom.comp (MvPolynomial.map (starRingEnd ℂ))

theorem homogeneous {n:ℕ} {p:P} (h:p.IsHomogeneous n):(sharp p).IsHomogeneous n:=(h.map (starRingEnd ℂ)).rename_isHomogeneous

theorem eval_sharp (x:C4) (p:P):mixedEval x (sharp p)=conj (mixedEval x p):=by
  induction p using MvPolynomial.induction_on with
  | C c=>simp [mixedEval,sharp,Complex.star_def]
  | add p q hp hq=>
    change eval _ (sharp (p+q))=conj (eval _ (p+q))
    simp only [map_add];exact congrArg₂ (·+·) hp hq
  | mul_X p j ih=>
    change eval _ (sharp (p*X j))=conj (eval _ (p*X j))
    simp only [map_mul];apply congrArg₂ (·*·) ih
    cases j <;> simp [sharp,exchange,Complex.star_def]

theorem deriv (j:MixedIndex) (p:P):pderiv (exchange j) (sharp p)=sharp (pderiv j p):=by
  change pderiv (exchange j) (rename exchange (map (starRingEnd ℂ) p))=rename exchange (map (starRingEnd ℂ) (pderiv j p))
  rw [pderiv_rename exchange.injective,pderiv_map]

theorem trace_deriv (j:MixedIndex) (p:P) : mixedTrace (pderiv j p)=pderiv j (mixedTrace p):=by
  rw [mixedTrace_apply,mixedTrace_apply,map_sum];apply Finset.sum_congr rfl;intro i _
  rw [pderiv_comm (Sum.inr i) j,pderiv_comm (Sum.inl i) j]

theorem product (p q:P):
    mixedTrace (p*sharp q)=mixedTrace p*sharp q+p*sharp (mixedTrace q)+∑ i:MixedIndex,pderiv i p*sharp (pderiv i q) := by
  have dl (i:Fin 4) (f:P):pderiv (Sum.inl i) (sharp f)=sharp (pderiv (Sum.inr i) f):=deriv (Sum.inr i) f
  have dr (i:Fin 4) (f:P):pderiv (Sum.inr i) (sharp f)=sharp (pderiv (Sum.inl i) f):=deriv (Sum.inl i) f
  rw [mixedTrace_apply,mixedTrace_apply,mixedTrace_apply,Fintype.sum_sum_type,map_sum,Finset.mul_sum,Finset.sum_mul,←Finset.sum_add_distrib,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _
  simp only [pderiv_mul,map_add,dl,dr]
  rw [pderiv_comm (Sum.inr i) (Sum.inl i) q];ring

theorem harmonic_product {p q:P} (hp:mixedTrace p=0) (hq:mixedTrace q=0) :
    mixedTrace (p*sharp q)=∑ i:MixedIndex,pderiv i p*sharp (pderiv i q) :=by rw [product,hp,hq,map_zero,zero_mul,mul_zero,zero_add,zero_add]

end AdS4CFT3.HarmonicAdjoint
#print axioms AdS4CFT3.HarmonicAdjoint.harmonic_product

