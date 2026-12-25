import AdS4CFT3.MellinOddKKRegularPhysicalWavePolynomial
/-!
# Exact original regular direct transfer and absolute physical Ward relation

All retained shells use the actual angular inverse with its
full absolute radial weights. The normalized direct result
is exactly the evaluation of our common polynomial ratio,
not merely a rationality assertion or a polynomial inferred
from sample values. The existing absolute Ward head stays
outside the ratio unchanged.
-/
namespace AdS4CFT3.MellinOddKKRegularAngularPolynomial
open Finset Polynomial
open MellinOddKKPrunedShellPhysicalTransfer (direct actual_in_band)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKPrunedShellNormalizedReadout (readout)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKChargeReadout (a₀ head₀)
noncomputable section

theorem direct_polynomial {A:ℚ} (HA:1/2<A) (j d k:ℕ)
    (H:d≤j) (K:k≤d):
    let J:=2*j
    direct A J (d:ℕ) (J-2*k)=(waveNumerator A d k).eval (J:ℚ)/
      (waveDenominator A d k).eval (J:ℚ):=by
  let J:=2*j
  let N:=2*(d-k)
  have HJ:2*d≤J:=by unfold J;omega
  have HJQ:2*(d:ℚ)≤J:=by exact_mod_cast HJ
  have HK:(J-(J-2*k))/2=k:=by omega
  change direct A J d (J-2*k)=(waveNumerator A d k).eval (J:ℚ)/
    (waveDenominator A d k).eval (J:ℚ)
  unfold direct
  rw [HK,min_eq_right K,envelope_exact A J d HJ]
  unfold waveNumerator waveDenominator
  rw [eval_mul,eval_mul,eval_mul,waveRadialSumPoly_eval]
  have E:(∑r∈range (k+1),radialFactor A J d r*scaleFactor A J r*
      readout (A+r) (J-2*r) (d-r) (J-2*k))=
      (∑r∈range (k+1),(radialCommonNumerator A d r).eval (J:ℚ)*
        (commonRowNumerator A d N r).eval (J:ℚ))/
        ((radialCommonDenominator d).eval (J:ℚ)*
          (commonRowDenominator A d N).eval (J:ℚ)):=by
    rw [sum_div]
    apply sum_congr rfl
    intro r hr
    have R:r≤k:=by have:=mem_range.mp hr;omega
    rw [radialCommon_exact HA J d r HJ (by omega),commonRow_exact HA j d k r H K R]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [E]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem actual_wave_polynomial (p i j d k:ℕ) (hp:1<(p:ℚ)) (H:d≤j) (K:k≤d):
    let A:=a₀ p+i;let J:=2*j
    transfer p i J d (J-2*k)=
      head₀ p i J*((waveNumerator A d k).eval (J:ℚ)/(waveDenominator A d k).eval (J:ℚ)):=by
  let A:=a₀ p+i
  let J:=2*j
  have HA:1/2<A:=by unfold A a₀;linarith [Nat.cast_nonneg (α:=ℚ) i]
  change transfer p i J d (J-2*k)=_
  rw [actual_in_band p i j d (J-2*k) hp (by omega),direct_polynomial HA j d k H K]

end
end AdS4CFT3.MellinOddKKRegularAngularPolynomial
