import AdS4CFT3.MellinOddKKRegularPhysicalWaveExact
import AdS4CFT3.MellinOddRRAllOddSeventhRawRatio
import AdS4CFT3.MellinOddRRAllOddAllDepthNormalizedSolve
/-!
# Actual seventh odd RR residue with short, independent Ward attachments

Direct Mellin s19 (physical twist 15). All twenty-seven true
ancestor contributions are taken from the original independent
RR triangular solve. At regular l≥6 the new proved common
polynomial wave ratio replaces each original short Ward
transfer exactly, without requiring any of the old charge-three
named wave lookup bridges. At l<6 the original exact clipped
algorithm remains in place. No candidate tree gain is used.
-/
namespace AdS4CFT3.MellinOddRRAllOddSeventhActualCompactResidue
open Finset Polynomial
open MellinOddKKChargeReadout (a₀)
open MellinOddRRAllOddAllDepthNormalizedSolve (coefficient rawRatio)
open MellinOddRRAllOddFifthShellData (shapeProduct)
open MellinOddKKAllDepthShortPhysicalTransfer (shortTransfer normalized)
open MellinOddKKPrunedShellPhysicalTransfer (direct)
open MellinOddKKRegularAngularPolynomial (waveNumerator waveDenominator direct_polynomial)
noncomputable section

def trueWave (i k l:ℕ):ℚ:=
  if 6≤l then
    (waveNumerator (a₀ 3+i) (6-i) k).eval ((2*(l+k):ℕ):ℚ)/
      (waveDenominator (a₀ 3+i) (6-i) k).eval ((2*(l+k):ℕ):ℚ)
  else shortTransfer (a₀ 3+i) (2*(l+k)) (6-i) (2*l)

theorem all_ancestor_waves (i k l:ℕ) (I:i<6) (K:k≤6-i):
    shortTransfer (a₀ 3+i) (2*(l+k)) (6-i) (2*l)=trueWave i k l:=by
  unfold trueWave
  split_ifs with H
  · have A0:1/2<a₀ 3+(i:ℚ):=by unfold a₀;linarith [Nat.cast_nonneg (α:=ℚ) i]
    rw [←normalized A0 (l+k) (6-i) (2*l),
      show 2*l=2*(l+k)-2*k by omega]
    exact direct_polynomial A0 (l+k) (6-i) k (by omega) K
  · rfl

def residue (l:ℕ):ℚ:=
  MellinOddRRAllOddSeventhRawRatio.ratio (2*l:ℕ)-
    ∑i:Fin 6,∑k∈range (6-i.val+1),
      shapeProduct (2*l:ℕ) k*coefficient i.val (l+k)*trueWave i.val k l

theorem actual_residue (l:ℕ):coefficient 6 l=residue l:=by
  unfold residue
  rw [coefficient]
  have E:rawRatio 6 l=MellinOddRRAllOddSeventhRawRatio.ratio (2*l:ℕ):=
    MellinOddRRAllOddSeventhRawRatio.coefficient (2*l)
  rw [E]
  congr 1
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro k hk
  rw [all_ancestor_waves i.val k l i.isLt (by have:=mem_range.mp hk;omega)]

end
end AdS4CFT3.MellinOddRRAllOddSeventhActualCompactResidue
