import AdS4CFT3.D4FluxActualBargmannPolynomialGram

/-! # True Gaussian pairing linearity and monomial matrix elements

The actual polynomial Gaussian pairing is conjugate-linear in
the first argument and linear in the second. Finite sums may
be taken under the actual integral because all polynomial
pairs were proved integrable. Its monomial matrix element is
the true coordinate factorial with the exact coefficient
phases. These are the algebraic tools for evaluating arbitrary
actual trace-product interactions in the oscillator model. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualBargmannGramLinearity
open MeasureTheory MvPolynomial
open scoped ComplexConjugate
open D4FluxActualDressedAlternantPieri (Polys)
open D4FluxActualSingleFlavorDressingImage (ActualExponent)
open D4FluxActualCartesianBargmannMonomials (Config gaussian factorialNorm exact_monomial_gram)
open D4FluxActualBargmannPolynomialGram (gram evalPair eval_pair_integrable)
variable {N:ℕ}
theorem gram_sum_left {ι:Type*} (s:Finset ι) (F:ι→Polys N) (G:Polys N):
    gram (∑i∈s,F i) G=∑i∈s,gram (F i) G:=by
  have E(x:Config N):evalPair (∑i∈s,F i) G x=∑i∈s,evalPair (F i) G x:=by
    simp [evalPair,map_sum,Finset.sum_mul]
  simp_rw [gram,E]
  rw [integral_finsetSum _ (fun i _=>eval_pair_integrable (F i) G)]
theorem gram_sum_right {ι:Type*} (s:Finset ι) (F:Polys N) (G:ι→Polys N):
    gram F (∑i∈s,G i)=∑i∈s,gram F (G i):=by
  have E(x:Config N):evalPair F (∑i∈s,G i) x=∑i∈s,evalPair F (G i) x:=by
    simp [evalPair,map_sum,Finset.mul_sum]
  simp_rw [gram,E]
  rw [integral_finsetSum _ (fun i _=>eval_pair_integrable F (G i))]
theorem gram_monomial (d e:ActualExponent N) (a b:ℂ):
    gram (monomial d a) (monomial e b)=conj a*b*(if d=e then (factorialNorm d:ℂ) else 0):=by
  have E(x:Config N):evalPair (monomial d a) (monomial e b) x=
      (conj a*b)*(conj (D4FluxActualCartesianBargmannMonomials.monomial d x)*
        D4FluxActualCartesianBargmannMonomials.monomial e x):=by
    simp only [evalPair,eval_monomial,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),
      D4FluxActualCartesianBargmannMonomials.monomial,map_mul]
    ring
  simp_rw [gram,E]
  rw [integral_const_mul,exact_monomial_gram]
theorem gram_monomial_one (d e:ActualExponent N):
    gram (monomial d (1:ℂ)) (monomial e 1)=if d=e then (factorialNorm d:ℂ) else 0:=by
  rw [gram_monomial,map_one,one_mul,one_mul]
theorem gram_add_right (F G H:Polys N):
    gram F (G+H)=gram F G+gram F H:=by
  have E(x:Config N):evalPair F (G+H) x=evalPair F G x+evalPair F H x:=by
    simp [evalPair,map_add,mul_add]
  simp_rw [gram,E]
  exact integral_add (eval_pair_integrable F G) (eval_pair_integrable F H)
theorem gram_add_left (F G H:Polys N):
    gram (F+G) H=gram F H+gram G H:=by
  have E(x:Config N):evalPair (F+G) H x=evalPair F H x+evalPair G H x:=by
    simp [evalPair,map_add,add_mul]
  simp_rw [gram,E]
  exact integral_add (eval_pair_integrable F H) (eval_pair_integrable G H)
end AdS4CFT3.D4FluxActualBargmannGramLinearity
#print axioms AdS4CFT3.D4FluxActualBargmannGramLinearity.gram_monomial
