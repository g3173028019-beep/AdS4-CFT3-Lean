import AdS4CFT3.D4FluxFiniteVacuumAngularExtraction

/-! # Actual angular overlaps of finite-rank vacuum polynomials

The polarized chiral ring is represented by functions on the unordered
configuration of lens spaces. The round product inner product pulls
back to a coefficient-diagonal Hermitian form; its weights are the
products of simplex factorials for the individual branes. Multiplication
on either side gives the fully inhomogeneous three-point angular
convolution, with independent compact and simultaneous Weyl symmetry.
This is not a determination of interacting SCFT correlators. -/
noncomputable section
namespace AdS4CFT3.D4FluxFiniteVacuumOverlapProduct
open MeasureTheory Gravity ABJM
open scoped ComplexConjugate
open ABJM.Hilbert (Exp)
open D4FluxFiniteRankVacuumLensAlgebra (invariant realize)
open D4FluxFiniteRowAngularGram (admissible unpack monomial measure normSq exponent recover kernel_integrable)
open D4FluxFiniteVacuumAngularExtraction (support term expansion coefficient)
variable {n k:ℕ} [NeZero k]
open Classical in
def weight (k:ℕ) (e:Exp n):ℂ:=if h:admissible k e then normSq (unpack e h) else 0
def value (P:invariant n k) (x:Fin n→Lens k):ℂ:=realize n k P (forgetOrdering x)
def pair (P Q:invariant n k):ℂ:=∫x,value P x*conj (value Q x) ∂measure k n
theorem exists_integral (P:invariant n k) (e:Exp n) (h:admissible k e):
    Integrable (fun x=>value P x*conj (term e x)) (measure k n) := by
  classical
  simp only [value,expansion,Finset.sum_mul,mul_assoc,term,dif_pos h]
  apply integrable_finsetSum
  intro f hf;simp only [dif_pos (support P f hf)];exact (kernel_integrable (unpack f (support P f hf)) (unpack e h)).const_mul _
theorem hermitian (P Q:invariant n k):
    pair P Q=∑e∈Q.val.support,conj (Q.val.coeff e)*P.val.coeff e*weight k e := by
  classical
  unfold pair
  have eq (x:Fin n→Lens k):
      value P x*conj (value Q x)=∑e∈Q.val.support,conj (Q.val.coeff e)*(value P x*conj (term e x)):=by
    conv_lhs=>rhs;rw [value,expansion]
    simp only [map_sum,map_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro e _;ring
  simp_rw [eq]
  rw [integral_finsetSum _ (fun e he=>(exists_integral P e (support Q e he)).const_mul _)]
  apply Finset.sum_congr rfl;intro e he
  have H:=support Q e he
  simp only [integral_const_mul,value,term,weight,dif_pos H,coefficient,recover,mul_assoc]
theorem three (P Q R:invariant n k):
    (∫x,value P x*value Q x*conj (value R x) ∂measure k n)=
       ∑e∈R.val.support,conj (R.val.coeff e)*
         (∑uv∈Finset.antidiagonal e,P.val.coeff uv.1*Q.val.coeff uv.2)*weight k e := by
  have prod (x:Fin n→Lens k):value (P*Q) x=value P x*value Q x:=by unfold value;rw [map_mul];rfl
  change (∫x, _ ∂_)=_
  simp_rw [←prod];rw [←pair,hermitian];apply Finset.sum_congr rfl;intro e _
  change conj _*(P.val*Q.val).coeff e*_=_
  rw [MvPolynomial.coeff_mul]
end AdS4CFT3.D4FluxFiniteVacuumOverlapProduct
#print axioms AdS4CFT3.D4FluxFiniteVacuumOverlapProduct.three
