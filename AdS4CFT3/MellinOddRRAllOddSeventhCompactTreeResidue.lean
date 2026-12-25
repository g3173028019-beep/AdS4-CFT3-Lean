import AdS4CFT3.MellinOddKKRegularPhysicalWaveExact
import AdS4CFT3.MellinOddKKAllDepthRelativePrimary
/-!
# True compact independent p3q6 and p5q5 residual requirements

The actual tree recursion already has exact bare poles and all
earlier true primary coefficients. Attach the new regular
common-denominator wave to its genuine original Ward transfer;
retain the original clipped transfer at low spin. The two
remaining gain identities are now precise compact residue
equalities, rather than a need to re-prove the many old named
source/head/wave attachments. They are not assumed to hold.
-/
namespace AdS4CFT3.MellinOddRRAllOddSeventhCompactTreeGains
open Finset Polynomial
open MellinOddKKChargeReadout (a₀ spectrum ward₀)
open MellinOddKKAllDepthNormalizedPhysicalSpectrum (coefficient)
open MellinOddKKAllDepthRelativePrimary (gain headRatio)
open MellinOddKKRelativeWeightShiftProducts (spinProduct)
open MellinOddKKAllDepthShortPhysicalTransfer (shortTransfer normalized)
open MellinOddKKRegularAngularPolynomial (waveNumerator waveDenominator direct_polynomial)
noncomputable section

def trueWave (p q i k l:ℕ):ℚ:=
  if q≤l then
    (waveNumerator (a₀ p+i) (q-i) k).eval ((2*(l+k):ℕ):ℚ)/
      (waveDenominator (a₀ p+i) (q-i) k).eval ((2*(l+k):ℕ):ℚ)
  else shortTransfer (a₀ p+i) (2*(l+k)) (q-i) (2*l)

theorem actual_wave (p q i k l:ℕ) (hp:1<(p:ℚ)) (I:i<q) (K:k≤q-i):
    shortTransfer (a₀ p+i) (2*(l+k)) (q-i) (2*l)=trueWave p q i k l:=by
  unfold trueWave
  split_ifs with H
  · have A:1/2<a₀ p+(i:ℚ):=by unfold a₀;linarith [Nat.cast_nonneg (α:=ℚ) i]
    rw [←normalized A (l+k) (q-i) (2*l),
      show 2*l=2*(l+k)-2*k by omega]
    exact direct_polynomial A (l+k) (q-i) k (by omega) K
  · rfl

def residue (p q l:ℕ):ℚ:=
  MellinOddKKAllBarePoleCoefficients.normalized p q l-
    ∑i:Fin q,∑k∈range (q-i.val+1),
      spinProduct (a₀ p) (2*l:ℕ) k*coefficient p i.val (l+k)*trueWave p q i.val k l

theorem actual_residue (p q l:ℕ) (hp:1<(p:ℚ)):
    coefficient p q l=residue p q l:=by
  unfold residue
  rw [coefficient]
  congr 1
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro k hk
  rw [actual_wave p q i.val k l hp i.isLt (by have:=mem_range.mp hk;omega)]

theorem headRatio_pos (p q J:ℕ) (hp:1<(p:ℚ)):
    0<headRatio p q J:=by
  unfold headRatio
  have H:1<(p:ℚ)+2*q:=by linarith [Nat.cast_nonneg (α:=ℚ) q]
  exact div_pos (MellinOddKKFiniteWardWindow.ward_pos H J)
    (mul_pos (by positivity) (MellinOddKKFiniteWardWindow.ward_pos hp J))

theorem gain_iff (p q l:ℕ) (hp:1<(p:ℚ)) (c:ℚ):
    gain p q l=c ↔residue p q l=headRatio p q (2*l)*c:=by
  unfold gain
  rw [actual_residue p q l hp,div_eq_iff (headRatio_pos p q (2*l) hp).ne',mul_comm c]

end
end AdS4CFT3.MellinOddRRAllOddSeventhCompactTreeGains
