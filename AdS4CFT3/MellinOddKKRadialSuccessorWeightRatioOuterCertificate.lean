import AdS4CFT3.MellinOddKKRadialSuccessorWeightRatioClosedCoefficient
import AdS4CFT3.MellinOddKKRadialSuccessorWeightRatioOuterPolynomial
/-!
# Actual regular shell coefficient meets its common positive degree witness

The finite family s≤d has one explicitly constructed positive
denominator of degree at most 2d and each cleared numerator is
of degree at most 2d+s≤3d. Attach these exact polynomials to the
already checked iterCoefficient and original weighted regular
shell. This is only the outer scalar factor, not the complete
angular/primary optical polynomial certificate.
-/
namespace AdS4CFT3.MellinOddKKRadialSuccessorWeightRatio
open Polynomial
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKPrimaryFourLegFactor (append)
noncomputable section

theorem split_ladder (x:ℚ) (d s:ℕ) (H:s≤d):
    poch x d=poch x (d-s)*poch (x+(d:ℚ)-s) s:=by
  calc
    _=poch x ((d-s)+s):=by rw [Nat.sub_add_cancel H]
    _=poch x (d-s)*poch (x+((d-s:ℕ):ℚ)) s:=append x (d-s) s
    _=_:=by rw [Nat.cast_sub H];congr 2 <;> ring

theorem common_factor_cancel (u v n a f m c₁ c₂ d₁ d₂:ℚ)
    (hn:n≠0) (ha:a≠0) (hc₁:c₁≠0) (hc₂:c₂≠0) (hd₁:d₁≠0) (hd₂:d₂≠0):
    u*f*v*m/(n*a*d₁*d₂)=
      (u*v/(n*a)*f*m*c₁*c₂)/((c₁*d₁)*(c₂*d₂)):=by
  field_simp [hn,ha,hc₁,hc₂,hd₁,hd₂] <;> ring

theorem iterCoefficient_poly {A:ℚ} (HA:1/2<A) (J d s:ℕ)
    (D:s≤d) (Hreg:2*d≤J):
    iterCoefficient A J s=
      (outerNumerator A d s).eval (J:ℚ)/(outerDenominator A d).eval (J:ℚ):=by
  have JQ:2*(d:ℚ)≤J:=by exact_mod_cast Hreg
  have DQ:(s:ℚ)≤d:=by exact_mod_cast D
  have AP:0<A:=by linarith
  have C₁:0<(J:ℚ)-d+1/2:=by linarith [Nat.cast_nonneg (α:=ℚ) d]
  have C₂:0<A+(J:ℚ)-d:=by linarith [Nat.cast_nonneg (α:=ℚ) d]
  have D₁:0<(J:ℚ)-s+1/2:=by linarith
  have D₂:0<A+(J:ℚ)-s:=by linarith
  have H₁:poch ((J:ℚ)-d+1/2) d=
      poch (J-d+1/2) (d-s)*poch (J-s+1/2) s:=by
    rw [split_ladder ((J:ℚ)-d+1/2) d s D,
      show (J:ℚ)-d+1/2+d-s=J-s+1/2 by ring]
  have H₂:poch (A+(J:ℚ)-d) d=
      poch (A+J-d) (d-s)*poch (A+J-s) s:=by
    rw [split_ladder (A+(J:ℚ)-d) d s D,
      show A+(J:ℚ)-d+d-s=A+J-s by ring]
  have F:((s.factorial:ℚ))≠0:=by exact_mod_cast Nat.factorial_ne_zero s
  rw [iterCoefficient_closed HA J s (by omega),outerDenominator_eval,H₁,H₂]
  unfold closedCoefficient outerNumerator
  simp only [eval_mul,eval_C,risingPoly_eval,fallingPoly_eval J (2*s) (by omega)]
  rw [show (J:ℚ)+(A-s+1/2)=A+J-s+1/2 by ring,
    show (J:ℚ)+(1/2-d)=J-d+1/2 by ring,
    show (J:ℚ)+(A-d)=A+J-d by ring]
  exact common_factor_cancel ((-1:ℚ)^s) (poch (A-1/2) s) (s.factorial:ℚ)
    (poch A s) (J.descFactorial (2*s):ℚ) (poch (A+J-s+1/2) s)
    (poch (J-d+1/2) (d-s)) (poch (A+J-d) (d-s))
    (poch (J-s+1/2) s) (poch (A+J-s) s) F (positive AP _).ne'
    (positive C₁ _).ne' (positive C₂ _).ne'
    (positive D₁ _).ne' (positive D₂ _).ne'

theorem outerWeight_certificate {A:ℚ} (HA:1/2<A) (J d s:ℕ)
    (D:s≤d) (Hreg:2*d≤J):
    0<(outerDenominator A d).eval (J:ℚ) ∧
    iterCoefficient A J s=(outerNumerator A d s).eval (J:ℚ)/(outerDenominator A d).eval (J:ℚ) ∧
    (outerDenominator A d).natDegree≤2*d ∧
    (outerNumerator A d s).natDegree≤3*d:=
  ⟨outerDenominator_positive HA d (by exact_mod_cast Hreg),
    iterCoefficient_poly HA J d s D Hreg,outerDenominator_degree A d,
    outerNumerator_degree A d s D⟩

theorem weighted_regular_polynomial {A:ℚ} (HA:1/2<A) (J d s L:ℕ)
    (D:s≤d) (Hreg:2*d≤J):
    weighted A J d s L=
      ((outerNumerator A d s).eval (J:ℚ)/(outerDenominator A d).eval (J:ℚ))*
        weighted (A+s) (J-2*s) (d-s) 0 L:=by
  rw [weighted_regular_iterate HA J d s L D Hreg,iterCoefficient_poly HA J d s D Hreg]

-- New actual scalar certificate, direct OLean verification only.
end
end AdS4CFT3.MellinOddKKRadialSuccessorWeightRatio
