import AdS4CFT3.MellinOddKKRegularAffineRisingPolynomial
import AdS4CFT3.MellinOddKKClippedRadialNormalizer
/-!
# Polynomial representation of the actual regular absolute envelope

The exact previously established regular branch has numerator
degree d and denominator degree 2d in physical spin. All
factors are retained, including the charge-dependent absolute
normalization. This neither changes the original clipped
branch nor retries any of its unfinished attachments.
-/
namespace AdS4CFT3.MellinOddKKRegularAngularPolynomial
open Polynomial
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKRadialSuccessorWeightRatio (risingPoly risingPoly_eval risingPoly_degree)
open MellinOddKKGeneralRadialEnvelopeFactor (closed)
open MellinOddKKClippedRadialNormalizer (clipped)
noncomputable section

def envelopeNumerator (A:ℚ) (d:ℕ):ℚ[X]:=
  C (4^d*poch A d^2/(d.factorial:ℚ))*risingPoly (A-d+1/2) d

def envelopeDenominator (A:ℚ) (d:ℕ):ℚ[X]:=
  risingPoly (2*A-1/2) d*risingPoly (A-d) d

theorem envelopeNumerator_eval (A J:ℚ) (d:ℕ):
    (envelopeNumerator A d).eval J=
      (4^d*poch A d^2/(d.factorial:ℚ))*poch (A+J-d+1/2) d:=by
  unfold envelopeNumerator
  rw [eval_mul,eval_C,risingPoly_eval,
    show J+(A-(d:ℚ)+1/2)=A+J-d+1/2 by ring]

theorem envelopeDenominator_eval (A J:ℚ) (d:ℕ):
    (envelopeDenominator A d).eval J=
      poch (2*A+J-1/2) d*poch (A+J-d) d:=by
  unfold envelopeDenominator
  rw [eval_mul,risingPoly_eval,risingPoly_eval,
    show J+(2*A-1/2)=2*A+J-1/2 by ring,
    show J+(A-(d:ℚ))=A+J-d by ring]

theorem envelopeNumerator_degree (A:ℚ) (d:ℕ):
    (envelopeNumerator A d).natDegree≤d:=
  (natDegree_C_mul_le _ _).trans (risingPoly_degree _ _)

theorem envelopeDenominator_degree (A:ℚ) (d:ℕ):
    (envelopeDenominator A d).natDegree≤2*d:=by
  unfold envelopeDenominator
  exact (natDegree_mul_le_of_le (risingPoly_degree _ _) (risingPoly_degree _ _)).trans (by omega)

theorem envelopeDenominator_positive {A J:ℚ} (HA:1/2<A) (d:ℕ)
    (H:2*(d:ℚ)≤J):
    0<(envelopeDenominator A d).eval J:=by
  rw [envelopeDenominator_eval]
  have HD:0≤(d:ℚ):=by positivity
  exact mul_pos (positive (by linarith) _) (positive (by linarith) _)

theorem envelope_exact (A:ℚ) (J d:ℕ) (H:2*d≤J):
    clipped A J d=(envelopeNumerator A d).eval (J:ℚ)/
      (envelopeDenominator A d).eval (J:ℚ):=by
  unfold clipped closed
  rw [if_pos H]
  dsimp only
  rw [Nat.cast_sub H,envelopeNumerator_eval,envelopeDenominator_eval]
  push_cast
  rw [show A+(d:ℚ)+((J:ℚ)-2*d)+1/2=A+J-d+1/2 by ring,
    show A+(d:ℚ)+((J:ℚ)-2*d)=A+J-d by ring]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end
end AdS4CFT3.MellinOddKKRegularAngularPolynomial
