import AdS4CFT3.MellinOddRRAllOddSeventhRawRatioCombine
import AdS4CFT3.MellinOddRRAllOddSeventhRawRatioConstants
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

theorem coefficient (J:ℕ):MellinOddRRAllOddUniversalRawNormalization.ratio 4 J=ratio J:=by
  unfold MellinOddRRAllOddUniversalRawNormalization.ratio
  rw [combine]
  norm_num only [show (4:ℕ)+2=6 by decide,dd6,K4]
  unfold MellinOddRRAllOddUniversalRawNormalization.shiftRatio combination ratio
  norm_num [poch]
  push_cast
  field_simp (disch:=positivity) <;> ring

theorem exact (l:ℕ):rawSpin 6 (2*l)=rawSpin 0 (2*l)*ratio (2*l:ℕ):=by
  have E:=MellinOddRRAllOddUniversalRawNormalization.exact 4 l
  change rawSpin 6 (2*l)=_ at E
  exact E.trans (congrArg (fun x:ℚ=>rawSpin 0 (2*l)*x) (coefficient (2*l)))

#print axioms exact
end
end AdS4CFT3.MellinOddRRAllOddSeventhRawRatio
