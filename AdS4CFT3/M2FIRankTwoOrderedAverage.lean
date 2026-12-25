import AdS4CFT3.M2FIRankTwoLocalizedMultitrace
import Mathlib.Algebra.Polynomial.Eval.Defs
/-! # Exact true Cartan average for arbitrary complex even Wick kernels
This is the analytic step needed for more than two ordered insertion
sites. A monomial in h=tanh((x₀−x₁)/2) is not generally a pure sech
moment. Weyl averaging kills the odd sector; writing h^(2n)=(1−s)^n,
s=sech²(gap), then uses the previously derived microscopic FI tower.
No positivity is asserted for general complex ordered insertions. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2FIRankTwo.Ordered
open Finset Polynomial QuantumGas Oscillatory MassGas MeasureTheory
abbrev Kernel:=Polynomial ℂ

def complexReadout (ζ:ℝ)(F:ℝ→ℂ):ℂ:=
  (((2:ℕ).factorial:ℂ)⁻¹*(∫x:Vec 2,twist (-ζ) x*(minor 1 x:ℂ)*F (gap x)))/partition 1 2 (2*ζ)

theorem compatible_real_readout (ζ:ℝ)(F:ℝ→ℝ):
    complexReadout ζ (fun t=>(F t:ℂ))=insert ζ F/partition 1 2 (2*ζ):=rfl

def wickPolynomial (P:Kernel):Kernel:=
  ∑k∈P.support,if k%2=0 then C (P.coeff k)*(1-X)^(k/2) else 0

theorem symmetric_power (k:ℕ)(z:ℂ):
    (z^k+(-z)^k)/2=if k%2=0 then (z^2)^(k/2) else 0:=by
  by_cases s:k%2=0
  · obtain ⟨m,h⟩:∃m,k=2*m:=⟨k/2,by omega⟩
    rw [if_pos s,h,pow_mul,pow_mul,neg_sq,show 2*m/2=m by omega];ring
  · obtain ⟨m,h⟩:∃m,k=2*m+1:=⟨k/2,by omega⟩
    rw [if_neg s,h,pow_succ,pow_succ,pow_mul,pow_mul,neg_sq];ring

theorem even_projection (P:Kernel)(z:ℂ):
    (wickPolynomial P).eval (1-z^2)=(P.eval z+P.eval (-z))/2:=by
  have expansion (w:ℂ):P.eval w=∑k∈P.support,P.coeff k*w^k:=by rw [eval_eq_sum,sum_def]
  rw [wickPolynomial,Polynomial.eval_finsetSum,expansion,expansion,←Finset.sum_add_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl;intro k _
  rw [show (P.coeff k*z^k+P.coeff k*(-z)^k)/2=P.coeff k*((z^k+(-z)^k)/2) by ring,
    symmetric_power]
  by_cases e:k%2=0
  · rw [if_pos e,if_pos e];simp only [eval_mul,eval_C,eval_pow,eval_sub,eval_one,eval_X];ring
  · simp [e]

theorem actual_Weyl_polynomial (P:Kernel)(sym:∀z:ℂ,P.eval (-z)=P.eval z)(t:ℝ):
    P.eval (Real.tanh t:ℂ)=∑m∈(wickPolynomial P).support,
      (wickPolynomial P).coeff m*(gapMoment m t:ℂ):=by
  let h:ℂ:=(Real.tanh t:ℂ)
  have e: (wickPolynomial P).eval (1-h^2)=P.eval h:=by rw [even_projection,sym];ring
  rw [←e,eval_eq_sum,sum_def]
  apply Finset.sum_congr rfl;intro k _
  have q:=congrArg ((↑):ℝ→ℂ) (gap_power_identity k t)
  simp only [Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_one] at q
  exact congrArg ((wickPolynomial P).coeff k * ·) q

theorem true_complex_average {I:Type*}(ζ:ℝ)(s:Finset I)(k:I→ℕ)(a:I→ℂ)(F:ℝ→ℂ)
    (data:∀t,F t=∑j∈s,a j*(gapMoment (k j) t:ℂ)):
    complexReadout ζ F=∑j∈s,a j*(exactGap (k j) ζ:ℂ):=by
  let entry(j:I)(x:Vec 2):ℂ:=twist (-ζ) x*(minor 1 x:ℂ)*(gapMoment (k j) (gap x):ℂ)
  have hi(j:I):Integrable (entry j):=integrable_bounded_probe ζ (gapMoment (k j)) (gapMoment_cont _) (gapMoment_bounded _)
  have expand(x:Vec 2):twist (-ζ) x*(minor 1 x:ℂ)*F (gap x)=∑j∈s,a j*entry j x:=by
    rw [data,Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;unfold entry;ring
  unfold complexReadout
  simp_rw [expand,integral_finsetSum s (fun j _=>(hi j).const_mul (a j)),integral_const_mul,
    Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl;intro j _
  rw [←all_normalized_moments];unfold normalizedGap physicalIntegral insert entry;ring

def gapReadout (ζ:ℝ)(P:Kernel):ℂ:=
  ∑m∈(wickPolynomial P).support,(wickPolynomial P).coeff m*(exactGap m ζ:ℂ)

theorem integrate_ordered_kernel (ζ:ℝ)(P:Kernel)(sym:∀z:ℂ,P.eval (-z)=P.eval z):
    complexReadout ζ (fun t=>P.eval (Real.tanh t:ℂ))=gapReadout ζ P:=
  true_complex_average _ _ id _ _ (actual_Weyl_polynomial P sym)

#print axioms integrate_ordered_kernel
end AdS4CFT3.M2FIRankTwo.Ordered
