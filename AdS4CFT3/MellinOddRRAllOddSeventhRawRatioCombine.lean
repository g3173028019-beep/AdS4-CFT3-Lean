import AdS4CFT3.MellinOddRRAllOddSeventhRawRatioData
import AdS4CFT3.MellinOddRRAllOddSeventhRawGrouped
/-!
# Exact normalized literal s19 RR source, all even spins

Reduce the eight genuine integer reciprocal labels to an exact
short rational function. The universal physical raw normalization
then supplies the relative original bare RR source. Lower physical
Ward ancestors have not been subtracted here.
-/
namespace AdS4CFT3.MellinOddRRAllOddSeventhRawRatio
open MellinOddKKCompositionQuadrature (poch)
open MellinOddRRAllOddHigherRawSpin (K)
open MellinOddRRAllOddAbsoluteNormalization (ddFactor)
open MellinOddRRAllOddUniversalShortRawProjector (shortSum reciprocal)
open MellinOddRRAllOddRawSpinParity (rawSpin)
noncomputable section

theorem combine (J:ℕ):shortSum 4 J=combination J:=by
  rw [MellinOddRRAllOddSeventhRawGrouped.grouped]
  unfold reciprocal combination
  norm_num [Nat.factorial,poch]
  field_simp (disch:=positivity) <;> ring

end
end AdS4CFT3.MellinOddRRAllOddSeventhRawRatio
