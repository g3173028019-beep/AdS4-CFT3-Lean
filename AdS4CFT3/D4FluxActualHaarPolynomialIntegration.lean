import AdS4CFT3.D4FluxActualHaarAllCartesianMoments
import AdS4CFT3.D4FluxActualTensorTestAdjoints

/-! # Explicit finite coefficient evaluation of actual scalar angular vertices

The complete real Haar monomial formula determines the integral of
an arbitrary complex Cartesian polynomial by its finite support.
Since Cartesian coordinate functions are real, conjugating its
coefficients is precisely pointwise conjugation on the true sphere.
Consequently arbitrary actual scalar three- and four-function
angular products are evaluated by one polynomial support sum, without
assuming independent coordinates or importing CFT interaction data. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualHaarPolynomialIntegration
open D4FluxChiralRaritaTwoFormRank (Axis)
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere complexify)
open D4FluxRealSpherePolynomialDensity (evalPoly coord)
open D4FluxRealSphereRotationalGreen (pair integral_pair)
open D4FluxActualHaarCoordinateGram (area)
open D4FluxActualHaarFourthEvenMoments (integralPoly integralPoly_apply eval_X)
open D4FluxActualHaarMonomialRecurrence (moment)
open D4FluxActualHaarAllCartesianMoments (odd_moment_zero exact_even_moment
  Ex numerator denominator evenMoment doubled)
open D4FluxActualTensorHaarHarmonicLayers (scalarRep)
open D4FluxActualTensorTestAdjoints (scalar_pair)
open MvPolynomial MeasureTheory
open scoped InnerProductSpace
def halfExponent (e:Ex):Ex:=Finsupp.equivFunOnFinite.symm (fun i=>e i/2)
def exactMoment (e:Ex):ℂ:=
  if ∀i:Axis,e i%2=0 then area*numerator (halfExponent e)/denominator (halfExponent e).degree else 0
theorem all_moments (e:Ex):moment e=exactMoment e:=by
  classical
  unfold exactMoment
  by_cases H:∀i:Axis,e i%2=0
  · rw [if_pos H]
    have E:doubled (halfExponent e)=e:=by
      ext i
      change e i/2+e i/2=e i
      have F:=H i;omega
    have Q:=exact_even_moment (halfExponent e)
    unfold evenMoment at Q;rw [E] at Q
    exact Q
  · rw [if_neg H]
    push_neg at H
    obtain ⟨i,hi⟩:=H
    exact odd_moment_zero e i (by omega)
theorem integrate_polynomial (f:P):
    integralPoly f=∑e∈f.support,f.coeff e*exactMoment e:=by
  classical
  nth_rewrite 1 [←f.support_sum_monomial_coeff]
  rw [map_sum]
  apply Finset.sum_congr rfl;intro e _
  have E:monomial e (f.coeff e)=f.coeff e • (monomial e 1:P):=by
    rw [smul_eq_C_mul,C_mul_monomial,mul_one]
  rw [E,map_smul,smul_eq_mul,show integralPoly (monomial e 1)=moment e from rfl,all_moments]
def conjugatePoly:P→+*P:=MvPolynomial.map (starRingEnd ℂ)
theorem conjugate_evaluation (f:P) (n:Sphere):
    evalPoly (conjugatePoly f) n=star (evalPoly f n):=by
  induction f using MvPolynomial.induction_on with
  | C c=>simp [conjugatePoly,D4FluxRealSpherePolynomialDensity.eval_apply]
  | add f g hf hg=>simp only [map_add,ContinuousMap.add_apply,star_add,hf,hg]
  | mul_X f i hf=>
    simp only [map_mul,ContinuousMap.mul_apply,star_mul,hf]
    rw [show conjugatePoly (X i)=X i by simp [conjugatePoly],eval_X]
    simp [coord,complexify,mul_comm]
theorem actual_pair_as_polynomial (f g:P):
    pair (evalPoly f) (evalPoly g)=integralPoly (conjugatePoly f*g):=by
  rw [integralPoly_apply,integral_pair,integral_pair]
  apply integral_congr_ae
  filter_upwards [] with n
  rw [map_mul,ContinuousMap.mul_apply,conjugate_evaluation]
  change evalPoly g n*star (evalPoly f n)=_ * _ * star (1:ℂ)
  rw [star_one,mul_one,mul_comm]
theorem actual_cubic_coefficients (f g h:P):
    let p:=conjugatePoly h*f*g
    inner ℂ (scalarRep h) (scalarRep (f*g))=∑e∈p.support,p.coeff e*exactMoment e:=by
  rw [scalar_pair,actual_pair_as_polynomial,←mul_assoc,integrate_polynomial]
theorem actual_quartic_coefficients (f g h u:P):
    let p:=conjugatePoly (h*u)*f*g
    inner ℂ (scalarRep (h*u)) (scalarRep (f*g))=∑e∈p.support,p.coeff e*exactMoment e:=by
  rw [scalar_pair,actual_pair_as_polynomial,←mul_assoc,integrate_polynomial]
end AdS4CFT3.D4FluxActualHaarPolynomialIntegration
#print axioms AdS4CFT3.D4FluxActualHaarPolynomialIntegration.all_moments
#print axioms AdS4CFT3.D4FluxActualHaarPolynomialIntegration.actual_cubic_coefficients
#print axioms AdS4CFT3.D4FluxActualHaarPolynomialIntegration.actual_quartic_coefficients
