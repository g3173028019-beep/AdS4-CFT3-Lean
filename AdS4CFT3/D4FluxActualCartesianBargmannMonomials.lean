import AdS4CFT3.D4FluxActualBargmannProbabilityMeasure
import AdS4CFT3.D4FluxActualMultiflavorResidualRing
import Mathlib.MeasureTheory.Integral.Pi

/-! # Exact Cartesian product Gaussian monomial Gram form

The specified independent holomorphic oscillator model uses the
actual probability product measure over all N×4 diagonal brane
coordinates. Fubini and the one-complex-coordinate factorial
integral give the complete true monomial Gram form:
orthogonal distinct exponent vectors and squared norm the
product of factorials of every actual coordinate occupation.
No finite-N generic-row assumption or interacting ABJM
normalization is inserted. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartesianBargmannMonomials
open MeasureTheory
open scoped ComplexConjugate
open D4FluxActualSingleFlavorPhysicalSelection (Slot)
open D4FluxActualSingleFlavorDressingImage (ActualExponent)
open D4FluxActualBargmannProbabilityMeasure (μ bare bare_integrable bare_overlap)
abbrev Config (N:ℕ):=Slot N→ℂ
def gaussian (N:ℕ):Measure (Config N):=Measure.pi (fun _:Slot N=>μ)
instance (N:ℕ):IsProbabilityMeasure (gaussian N):=inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _:Slot N=>μ)))
variable {N:ℕ}
def monomial (d:ActualExponent N) (x:Config N):ℂ:=∏s:Slot N,x s^(d s)
def factorialNorm (d:ActualExponent N):ℕ:=∏s:Slot N,(d s).factorial
theorem factorialNorm_pos (d:ActualExponent N):0<factorialNorm d:=
  Finset.prod_pos (fun _ _=>Nat.factorial_pos _)
theorem pair_factor (d e:ActualExponent N) (x:Config N):
    conj (monomial d x)*monomial e x=∏s:Slot N,bare (d s) (e s) (x s):=by
  rw [monomial,monomial,map_prod,←Finset.prod_mul_distrib]
  rfl
theorem pair_integrable (d e:ActualExponent N):
    Integrable (fun x:Config N=>conj (monomial d x)*monomial e x) (gaussian N):=by
  simp_rw [pair_factor]
  exact MeasureTheory.Integrable.fintype_prod_dep (fun s:Slot N=>bare_integrable (d s) (e s))
theorem exact_monomial_gram (d e:ActualExponent N):
    (∫x:Config N,conj (monomial d x)*monomial e x ∂gaussian N)=
      if d=e then (factorialNorm d:ℂ) else 0:=by
  classical
  simp_rw [pair_factor]
  change (∫x:Config N,∏s:Slot N,bare (d s) (e s) (x s) ∂Measure.pi (fun _:Slot N=>μ))=_
  rw [integral_fintype_prod_eq_prod]
  simp_rw [bare_overlap]
  by_cases H:d=e
  · subst e
    simp [factorialNorm]
  · rw [if_neg H]
    have E:∃s:Slot N,d s≠e s:=by
      by_contra! Z
      exact H (Finsupp.ext Z)
    obtain ⟨s,hs⟩:=E
    exact Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs)
theorem physical_monomial_eval (d:ActualExponent N) (x:Config N):
    MvPolynomial.eval x (MvPolynomial.monomial d (1:ℂ))=monomial d x:=by
  rw [MvPolynomial.eval_monomial,one_mul,Finsupp.prod_fintype _ _ (fun _=>pow_zero _)]
  rfl
end AdS4CFT3.D4FluxActualCartesianBargmannMonomials
#print axioms AdS4CFT3.D4FluxActualCartesianBargmannMonomials.exact_monomial_gram
