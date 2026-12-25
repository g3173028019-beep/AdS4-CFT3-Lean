import AdS4CFT3.MellinOddKKRegularAngularCommonRowExact
import AdS4CFT3.MellinOddKKRegularRadialCommonWeight
import AdS4CFT3.MellinOddKKRegularAbsoluteEnvelopePolynomial
/-!
# One exact positive common denominator for the regular physical wave

The angular denominator, radial denominator and absolute
envelope denominator are all common to every retained shell.
For fixed A,d and loss k≤d, put N=2(d−k). The original wave
has a polynomial numerator bounded by 7d+3N and denominator
bounded by 5d+2N. In particular these bounds are at most 13d
and 9d. No number of sampled spins enters the construction.
-/
namespace AdS4CFT3.MellinOddKKRegularAngularPolynomial
open Finset Polynomial
noncomputable section

def waveRadialSumPoly (A:ℚ) (d k:ℕ):ℚ[X]:=
  ∑r∈range (k+1),radialCommonNumerator A d r*
    commonRowNumerator A d (2*(d-k)) r

def waveNumerator (A:ℚ) (d k:ℕ):ℚ[X]:=
  envelopeNumerator A d*waveRadialSumPoly A d k

def waveDenominator (A:ℚ) (d k:ℕ):ℚ[X]:=
  envelopeDenominator A d*radialCommonDenominator d*
    commonRowDenominator A d (2*(d-k))

theorem waveRadialSumPoly_eval (A J:ℚ) (d k:ℕ):
    (waveRadialSumPoly A d k).eval J=
      ∑r∈range (k+1),(radialCommonNumerator A d r).eval J*
        (commonRowNumerator A d (2*(d-k)) r).eval J:=by
  unfold waveRadialSumPoly
  change (evalRingHom J) _=_
  rw [map_sum]
  apply sum_congr rfl
  intro r hr
  exact eval_mul

theorem waveRadialSumPoly_degree (A:ℚ) (d k:ℕ) (K:k≤d):
    (waveRadialSumPoly A d k).natDegree≤6*d+3*(2*(d-k)):=by
  unfold waveRadialSumPoly
  apply natDegree_sum_le_of_forall_le
  intro r hr
  have R:r≤d:=by have:=mem_range.mp hr;omega
  have H:=natDegree_mul_le_of_le (radialCommonNumerator_degree A d r R)
    (commonRowNumerator_degree_sharp A d (2*(d-k)) r R)
  exact H.trans (by omega)

theorem waveNumerator_degree_sharp (A:ℚ) (d k:ℕ) (K:k≤d):
    (waveNumerator A d k).natDegree≤7*d+3*(2*(d-k)):=by
  unfold waveNumerator
  exact (natDegree_mul_le_of_le (envelopeNumerator_degree A d)
    (waveRadialSumPoly_degree A d k K)).trans (by omega)

theorem waveDenominator_degree_sharp (A:ℚ) (d k:ℕ):
    (waveDenominator A d k).natDegree≤5*d+2*(2*(d-k)):=by
  unfold waveDenominator
  exact (natDegree_mul_le_of_le
    (natDegree_mul_le_of_le (envelopeDenominator_degree A d)
      (radialCommonDenominator_degree d))
    (commonRowDenominator_degree_sharp A d (2*(d-k)))).trans (by omega)

theorem waveNumerator_degree (A:ℚ) (d k:ℕ) (K:k≤d):
    (waveNumerator A d k).natDegree≤13*d:=
  (waveNumerator_degree_sharp A d k K).trans (by omega)

theorem waveDenominator_degree (A:ℚ) (d k:ℕ):
    (waveDenominator A d k).natDegree≤9*d:=
  (waveDenominator_degree_sharp A d k).trans (by omega)

theorem waveDenominator_positive {A J:ℚ} (HA:1/2<A) (d k:ℕ) (H:2*(d:ℚ)≤J):
    0<(waveDenominator A d k).eval J:=by
  unfold waveDenominator
  rw [eval_mul,eval_mul]
  exact mul_pos (mul_pos (envelopeDenominator_positive HA d H)
    (radialCommonDenominator_positive J d H))
    (commonRow_positive HA d (2*(d-k)) H)

end
end AdS4CFT3.MellinOddKKRegularAngularPolynomial
