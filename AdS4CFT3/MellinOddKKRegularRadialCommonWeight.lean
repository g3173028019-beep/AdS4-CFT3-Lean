import AdS4CFT3.MellinOddKKRegularAffineRisingPolynomial
import AdS4CFT3.MellinOddKKGeneralRadialShellRatio
/-!
# Common radial scalar denominator directly from the original shell

The exact radialFactor times scaleFactor has a single
spin-dependent denominator (J−r+1/2)_r. Within the retained
family r≤d, complete it by a length-(d−r) prefix to the
same (J−d+1/2)_d. The original absolute common envelope
is not included here. Unlike an interpolation, the
completed numerator is built from the original factors.
-/
namespace AdS4CFT3.MellinOddKKRegularAngularPolynomial
open Finset Polynomial
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKRadialSuccessorWeightRatio (risingPoly risingPoly_eval risingPoly_degree
  fallingPoly fallingPoly_eval fallingPoly_degree)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
noncomputable section

def radialCommonDenominator (d:ℕ):ℚ[X]:=risingPoly (1/2-d) d

def radialConst (A:ℚ) (d r:ℕ):ℚ:=
  (-1:ℚ)^r*poch (-(d:ℚ)) r*poch (A-1/2) r/
    ((r.factorial:ℚ)*4^r*poch A r^3)

def radialCommonNumerator (A:ℚ) (d r:ℕ):ℚ[X]:=
  C (radialConst A d r)*affineRisingPoly (-1) (3/2-2*A-d) r*
    fallingPoly (2*r)*risingPoly (1/2-d) (d-r)

theorem radialCommonDenominator_eval (J:ℚ) (d:ℕ):
    (radialCommonDenominator d).eval J=poch (J-d+1/2) d:=by
  unfold radialCommonDenominator
  rw [risingPoly_eval,show J+(1/2-(d:ℚ))=J-d+1/2 by ring]

theorem radialCommonNumerator_eval (A:ℚ) (J d r:ℕ) (H:2*r≤J):
    (radialCommonNumerator A d r).eval (J:ℚ)=
      radialConst A d r*poch (3/2-2*A-J-d) r*
        (J.descFactorial (2*r):ℚ)*poch (J-d+1/2) (d-r):=by
  unfold radialCommonNumerator
  rw [eval_mul,eval_mul,eval_mul,eval_C,affineRisingPoly_eval,fallingPoly_eval J (2*r) H,
    risingPoly_eval,show (-1:ℚ)*J+(3/2-2*A-d)=3/2-2*A-J-d by ring,
    show (J:ℚ)+(1/2-d)=J-d+1/2 by ring]

theorem radialCommonDenominator_positive (J:ℚ) (d:ℕ) (H:2*(d:ℚ)≤J):
    0<(radialCommonDenominator d).eval J:=by
  rw [radialCommonDenominator_eval]
  exact positive (by linarith [Nat.cast_nonneg (α:=ℚ) d]) _

theorem radialCommonDenominator_degree (d:ℕ):
    (radialCommonDenominator d).natDegree≤d:=risingPoly_degree _ _

theorem radialCommonNumerator_degree (A:ℚ) (d r:ℕ) (R:r≤d):
    (radialCommonNumerator A d r).natDegree≤d+2*r:=by
  unfold radialCommonNumerator
  have E:=natDegree_mul_le_of_le
    (natDegree_mul_le_of_le
      ((natDegree_C_mul_le (radialConst A d r) (affineRisingPoly (-1) (3/2-2*A-d) r)).trans
        (affineRisingPoly_degree (-1) (3/2-2*A-d) r))
      (fallingPoly_degree (2*r)))
    (risingPoly_degree (1/2-d) (d-r))
  exact E.trans (by omega)

theorem radialCommon_exact {A:ℚ} (HA:1/2<A) (J d r:ℕ) (H:2*d≤J) (R:r≤d):
    radialFactor A J d r*scaleFactor A J r=
      (radialCommonNumerator A d r).eval (J:ℚ)/
        (radialCommonDenominator d).eval (J:ℚ):=by
  have HJ:2*(d:ℚ)≤J:=by exact_mod_cast H
  have RQ:(r:ℚ)≤d:=by exact_mod_cast R
  have E:poch ((J:ℚ)-d+1/2) d=
      poch (J-d+1/2) (d-r)*poch (1/2+J-r) r:=by
    have T:=append ((J:ℚ)-d+1/2) (d-r) r
    rw [Nat.sub_add_cancel R,Nat.cast_sub R,
      show (J:ℚ)-d+1/2+((d:ℚ)-r)=1/2+J-r by ring] at T
    exact T
  rw [radialCommonNumerator_eval A J d r (by omega),radialCommonDenominator_eval,E]
  have P:poch ((J:ℚ)-d+1/2) (d-r)≠0:=(positive (by linarith [Nat.cast_nonneg (α:=ℚ) d]) _).ne'
  have Q:poch (1/2+(J:ℚ)-r) r≠0:=(positive (by linarith [Nat.cast_nonneg (α:=ℚ) d]) _).ne'
  have A0:poch A r≠0:=(positive (by linarith) _).ne'
  unfold radialFactor scaleFactor radialConst
  have P':poch (1/2+(J:ℚ)-d) (d-r)≠0:=by
    rw [show 1/2+(J:ℚ)-d=J-d+1/2 by ring]
    exact P
  rw [show (J:ℚ)-d+1/2=1/2+J-d by ring]
  field_simp [P',Q,A0] <;> ring
  rw [mul_assoc _ (poch (1/2+(J:ℚ)-d) (d-r)) _,mul_inv_cancel₀ P',mul_one]

end
end AdS4CFT3.MellinOddKKRegularAngularPolynomial
