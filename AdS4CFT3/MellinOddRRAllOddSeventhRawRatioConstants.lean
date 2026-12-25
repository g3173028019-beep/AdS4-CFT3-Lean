import AdS4CFT3.MellinOddRRAllOddUniversalRawNormalization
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

theorem dd6:ddFactor 6=16384/97692469875:=by
  norm_num [ddFactor,MellinOddRRAllOddAbsoluteNormalization.P,poch,Nat.factorial]
theorem K4:K 4=79163464755375/35184372088832:=by
  norm_num [K,MellinOddRRAllOddResultRational.commonQ,MellinOddRRAllOddResultRational.half,
    MellinOddRRAllOddBarnesModePolynomial.pref,MellinOddRRAllOddResultRational.b,poch,Nat.factorial]

end
end AdS4CFT3.MellinOddRRAllOddSeventhRawRatio
