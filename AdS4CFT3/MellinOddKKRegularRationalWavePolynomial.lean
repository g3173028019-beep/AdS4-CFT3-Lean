import AdS4CFT3.MellinOddKKRegularPhysicalWaveExact
import AdS4CFT3.MellinOddKKRegularTransferRationality
import AdS4CFT3.MellinOddKKRegularPolynomialContinuation
/-!
# Explicit polynomial ratio for the actual continuous regular wave

The already established rational spin function is identified
with the new common-denominator formula on every regular
rational J, via its exact physical even-spin restriction.
The physical recurrence can now consume the same explicit
low-degree polynomial witness without rebuilding a product
over the many separate observation/radial denominators.
-/
namespace AdS4CFT3.MellinOddKKRegularAngularPolynomial
open Polynomial
open MellinOddKKRegularSpinRationalTransfer (wave)
open MellinOddKKAllDepthShortPhysicalTransfer (normalized)
noncomputable section

theorem physical_wave_eval {A:ℚ} (HA:1/2<A) (j d k:ℕ)
    (H:d≤j) (K:k≤d):
    wave A ((2*j:ℕ):ℚ) d k=(waveNumerator A d k).eval ((2*j:ℕ):ℚ)/
      (waveDenominator A d k).eval ((2*j:ℕ):ℚ):=by
  rw [←MellinOddKKRegularSpinRationalTransfer.exact A j d k H K,
    ←normalized HA j d (2*(j-k)),show 2*(j-k)=2*j-2*k by omega]
  exact direct_polynomial HA j d k H K

theorem rational_wave_eval {A:ℚ} (HA:1/2<A) (d k:ℕ) (K:k≤d):
    ∀J:ℚ,2*(d:ℚ)≤J→wave A J d k=
      (waveNumerator A d k).eval J/(waveDenominator A d k).eval J:=
  rational_continuation d (fun J=>wave A J d k)
    (waveNumerator A d k) (waveDenominator A d k)
    (MellinOddKKRegularTransferRationality.wave_rat HA d k K)
    (fun J H=>(waveDenominator_positive HA d k H).ne')
    (fun j H=>physical_wave_eval HA j d k H K)

end
end AdS4CFT3.MellinOddKKRegularAngularPolynomial
