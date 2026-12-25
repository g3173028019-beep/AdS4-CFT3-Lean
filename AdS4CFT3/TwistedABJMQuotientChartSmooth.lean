import AdS4CFT3.TwistedABJMSymmetricQuotientChart
import Mathlib.Analysis.Calculus.ContDiff.Operations
/-! # The actual coefficient and quotient charts are polynomial-smooth
Every physical characteristic coefficient and every symmetric
monic remainder coefficient is the specialization of a universal
multivariate polynomial in finitely many chart coordinates.
Consequently both maps are complex smooth and their Fréchet
derivatives vary continuously through same-node root collisions.
This establishes smoothness for the exact quotient equations,
not for an assumed substitute for the microscopic row functions. -/
noncomputable section
open scoped Classical Polynomial Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter Polynomial

theorem mvPolynomial_eval_contDiff {σ:Type*}[Fintype σ](p:MvPolynomial σ ℂ):
    ContDiff ℂ 2 (fun z:σ→ℂ=>MvPolynomial.eval z p):=by
  induction p using MvPolynomial.induction_on with
  | C r=>simpa only [MvPolynomial.eval_C] using (contDiff_const (c:=r) :
      ContDiff ℂ 2 (fun _:σ→ℂ=>r))
  | add p q hp hq=>
    simpa only [map_add] using hp.add hq
  | mul_X p i hp=>
    simpa only [map_mul,MvPolynomial.eval_X] using hp.mul (contDiff_apply ℂ (fun _ : σ=>ℂ) i)

theorem characteristic_coefficient_polynomial {N:ℕ}{σ:Type*}[Fintype σ]
    (f:Fin N→σ)(z:σ→ℂ)(m:ℕ):
    (characteristic (z∘f)).coeff m=
      MvPolynomial.eval z ((characteristic (fun i:Fin N=>MvPolynomial.X (f i))).coeff m):=by
  have E:=characteristic_map (MvPolynomial.eval z) (fun i:Fin N=>MvPolynomial.X (f i))
  have H:(MvPolynomial.eval z)∘(fun i:Fin N=>MvPolynomial.X (f i))=z∘f:=by
    funext i;simp
  rw [H] at E
  rw [←E,Polynomial.coeff_map]

theorem characteristic_coefficient_contDiff {N:ℕ}{σ:Type*}[Fintype σ](f:Fin N→σ)(m:ℕ):
    ContDiff ℂ 2 (fun z:σ→ℂ=>(characteristic (z∘f)).coeff m):=by
  simp_rw [characteristic_coefficient_polynomial]
  exact mvPolynomial_eval_contDiff _

theorem coefficient_map_contDiff (N:ℕ):ContDiff ℂ 2 (coefficientMap (N:=N)):=by
  apply contDiff_pi.mpr
  rintro (i|j)
  · exact characteristic_coefficient_contDiff (Sum.inl:Fin N→CoeffIndex N) i.val
  · exact characteristic_coefficient_contDiff (Sum.inr:Fin N→CoeffIndex N) j.val

theorem quotientLowerR_coefficient_polynomial {N:ℕ}(k:ℕ)(Y:Flavors)(z:CoeffPoint N)(m:ℕ):
    (quotientLowerR k Y (fun a=>(Y a)⁻¹) z).coeff m=
    MvPolynomial.eval z ((quotientLowerR k (fun a=>MvPolynomial.C (Y a))
      (fun a=>MvPolynomial.C ((Y a)⁻¹)) (MvPolynomial.X:CoeffIndex N→MvPolynomial (CoeffIndex N) ℂ)).coeff m):=by
  have E:=quotientLowerR_map (MvPolynomial.eval z) k (fun a=>MvPolynomial.C (Y a))
    (fun a=>MvPolynomial.C ((Y a)⁻¹)) (MvPolynomial.X:CoeffIndex N→MvPolynomial (CoeffIndex N) ℂ)
  have A:(MvPolynomial.eval z)∘(fun a=>MvPolynomial.C (Y a))=Y:=by funext a;simp
  have B:(MvPolynomial.eval z)∘(fun a=>MvPolynomial.C ((Y a)⁻¹))=(fun a=>(Y a)⁻¹):=by funext a;simp
  have C:(MvPolynomial.eval z)∘(MvPolynomial.X:CoeffIndex N→MvPolynomial (CoeffIndex N) ℂ)=z:=by funext i;simp
  rw [A,B,C] at E
  rw [←E,Polynomial.coeff_map]

theorem quotientUpperR_coefficient_polynomial {N:ℕ}(k:ℕ)(τ:ℂ)(Y:Flavors)(z:CoeffPoint N)(m:ℕ):
    (quotientUpperR k τ Y (fun a=>(Y a)⁻¹) z).coeff m=
    MvPolynomial.eval z ((quotientUpperR k (MvPolynomial.C τ) (fun a=>MvPolynomial.C (Y a))
      (fun a=>MvPolynomial.C ((Y a)⁻¹)) (MvPolynomial.X:CoeffIndex N→MvPolynomial (CoeffIndex N) ℂ)).coeff m):=by
  have E:=quotientUpperR_map (MvPolynomial.eval z) k (MvPolynomial.C τ) (fun a=>MvPolynomial.C (Y a))
    (fun a=>MvPolynomial.C ((Y a)⁻¹)) (MvPolynomial.X:CoeffIndex N→MvPolynomial (CoeffIndex N) ℂ)
  have A:(MvPolynomial.eval z)∘(fun a=>MvPolynomial.C (Y a))=Y:=by funext a;simp
  have B:(MvPolynomial.eval z)∘(fun a=>MvPolynomial.C ((Y a)⁻¹))=(fun a=>(Y a)⁻¹):=by funext a;simp
  have C:(MvPolynomial.eval z)∘(MvPolynomial.X:CoeffIndex N→MvPolynomial (CoeffIndex N) ℂ)=z:=by funext i;simp
  rw [A,B,C,MvPolynomial.eval_C] at E
  rw [←E,Polynomial.coeff_map]

theorem quotient_rows_contDiff {N:ℕ}(k:ℕ)(τ:ℂ)(Y:Flavors):
    ContDiff ℂ 2 (quotientRows (N:=N) k τ Y):=by
  apply contDiff_pi.mpr
  rintro (i|j)
  · change ContDiff ℂ 2 (fun z:CoeffPoint N=>(quotientLowerR k Y (fun a=>(Y a)⁻¹) z).coeff i.val)
    simp_rw [quotientLowerR_coefficient_polynomial]
    exact mvPolynomial_eval_contDiff _
  · change ContDiff ℂ 2 (fun z:CoeffPoint N=>(quotientUpperR k τ Y (fun a=>(Y a)⁻¹) z).coeff j.val)
    simp_rw [quotientUpperR_coefficient_polynomial]
    exact mvPolynomial_eval_contDiff _

theorem coefficient_derivative_continuous(N:ℕ):
    Continuous (fderiv ℂ (coefficientMap (N:=N))):=
  (coefficient_map_contDiff N).continuous_fderiv (by norm_num)

theorem quotient_derivative_continuous {N:ℕ}(k:ℕ)(τ:ℂ)(Y:Flavors):
    Continuous (fderiv ℂ (quotientRows (N:=N) k τ Y)):=
  (quotient_rows_contDiff k τ Y).continuous_fderiv (by norm_num)

#print axioms coefficient_map_contDiff
#print axioms quotient_rows_contDiff
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
