import AdS4CFT3.D4FluxActualCartesianBargmannMonomials

/-! # Actual Bargmann Gram form on the full Cartesian polynomial space

For arbitrary holomorphic polynomials in the 4N independent
diagonal coordinates, the true Gaussian probability overlap
is a finite coefficient sum with factorial weights. This
proves all polynomial pairs integrable, gives a positive
definite exact Gram form, and identifies the physical
free oscillator occupation normalization at any finite
N. Restricting to the genuine phase/Weyl invariant sector
will give its actual oscillator-model overlap, not the
interacting SCFT correlator. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualBargmannPolynomialGram
open MeasureTheory MvPolynomial
open scoped ComplexConjugate
open D4FluxActualDressedAlternantPieri (Polys)
open D4FluxActualSingleFlavorPhysicalSelection (Slot)
open D4FluxActualSingleFlavorDressingImage (ActualExponent)
open D4FluxActualCartesianBargmannMonomials (Config gaussian factorialNorm factorialNorm_pos pair_integrable exact_monomial_gram)
variable {N:ℕ}
def evalPair (F G:Polys N) (x:Config N):ℂ:=conj (eval x F)*eval x G
def gram (F G:Polys N):ℂ:=∫x:Config N,evalPair F G x ∂gaussian N
theorem eval_expansion (F:Polys N) (x:Config N):
    eval x F=∑d∈F.support,F.coeff d*D4FluxActualCartesianBargmannMonomials.monomial d x:=by
  calc
    _=eval x (∑d∈F.support,monomial d (F.coeff d)):=by rw [F.support_sum_monomial_coeff]
    _=_:=by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro d _
      rw [eval_monomial,Finsupp.prod_fintype _ _ (fun _=>pow_zero _)]
      rfl
def term (F G:Polys N) (d e:ActualExponent N) (x:Config N):ℂ:=
  (conj (F.coeff d)*G.coeff e)*
    (conj (D4FluxActualCartesianBargmannMonomials.monomial d x)*D4FluxActualCartesianBargmannMonomials.monomial e x)
theorem pair_expansion (F G:Polys N) (x:Config N):
    evalPair F G x=∑d∈F.support,∑e∈G.support,term F G d e x:=by
  rw [evalPair,eval_expansion,eval_expansion,map_sum,Finset.sum_mul]
  simp_rw [Finset.mul_sum,map_mul]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro e _
  unfold term
  ring
theorem term_integrable (F G:Polys N) (d e:ActualExponent N):
    Integrable (term F G d e) (gaussian N):=(pair_integrable d e).const_mul _
theorem eval_pair_integrable (F G:Polys N):Integrable (evalPair F G) (gaussian N):=by
  have E:evalPair F G=fun x=>∑d∈F.support,∑e∈G.support,term F G d e x:=funext (pair_expansion F G)
  rw [E]
  exact integrable_finsetSum _ (fun d _=>integrable_finsetSum _ (fun e _=>term_integrable F G d e))
theorem term_integral (F G:Polys N) (d e:ActualExponent N):
    (∫x:Config N,term F G d e x ∂gaussian N)=
      (conj (F.coeff d)*G.coeff e)*(if d=e then (factorialNorm d:ℂ) else 0):=by
  simp only [term]
  rw [integral_const_mul,exact_monomial_gram]
theorem actual_gram (F G:Polys N):
    gram F G=∑d∈F.support,conj (F.coeff d)*G.coeff d*(factorialNorm d:ℂ):=by
  classical
  simp_rw [gram,pair_expansion]
  rw [integral_finsetSum _ (fun d _=>integrable_finsetSum _ (fun e _=>term_integrable F G d e))]
  simp_rw [integral_finsetSum _ (fun e _=>term_integrable F G _ e),term_integral]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_eq_single d]
  · simp
  · intro e _ H
    simp [Ne.symm H]
  · intro H
    have Z:G.coeff d=0:=notMem_support_iff.mp H
    simp [Z]
theorem gram_self_real (F:Polys N):
    gram F F= (((∑d∈F.support,‖F.coeff d‖^2*(factorialNorm d:ℝ)):ℝ):ℂ):=by
  rw [actual_gram,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [mul_comm (conj (F.coeff d)) (F.coeff d),Complex.mul_conj',Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast]
theorem gram_self_pos (F:Polys N) (h:F≠0):
    0<(gram F F).re:=by
  rw [gram_self_real,Complex.ofReal_re]
  obtain ⟨d,hd⟩:=exists_coeff_ne_zero h
  have E:d∈F.support:=mem_support_iff.mpr hd
  have P:0<‖F.coeff d‖^2*(factorialNorm d:ℝ):=
    mul_pos (pow_pos (norm_pos_iff.mpr hd) _) (by exact_mod_cast factorialNorm_pos d)
  exact lt_of_lt_of_le P (Finset.single_le_sum (f:=fun e=>‖F.coeff e‖^2*(factorialNorm e:ℝ)) (fun e _=>mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) E)
theorem gram_self_zero_iff (F:Polys N):gram F F=0↔F=0:=by
  constructor
  · intro H
    by_contra! Z
    have E:=gram_self_pos F Z
    simp [H] at E
  · rintro rfl
    simp [gram,evalPair]
end AdS4CFT3.D4FluxActualBargmannPolynomialGram
#print axioms AdS4CFT3.D4FluxActualBargmannPolynomialGram.actual_gram
#print axioms AdS4CFT3.D4FluxActualBargmannPolynomialGram.gram_self_zero_iff
