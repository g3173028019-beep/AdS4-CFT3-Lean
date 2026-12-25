import AdS4CFT3.MellinOddRRAllOddSeventhTreePredictionFrame
import AdS4CFT3.MellinOddRRAllOddSeventhTreeRatioSum
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryGain
import AdS4CFT3.MellinOddRRAllOddSixthTreeRatio
/-!
# Given the two identified physical gains, exact independent s19 tree cut

All seven true absolute tree insertions and free spinning Gram
norms enter the square sum. Restore the original independent
leading normalization; the RR source is not used as a premise.
The two still-pending actual p3q6 and p5q5 primary gain equalities
are explicit hypotheses, not assumed physical results.
-/
namespace AdS4CFT3.MellinOddRRAllOddSeventhTreeRatio
open Finset
open MellinOddRRAllOddTreeCut (prediction vertex)
open MellinOddRRAllOddSeventhTreeLeading (L₁₅ gravity6)
open MellinOddRRAllOddSixthTreeLeading (L₁₃ gravity5)
open MellinOddRRAllOddFifthTreeNormRatios (L₁₁ gravity4)
open MellinOddRRAllOddFourthTreeNormRatios (L₉ gravity3)
open MellinOddRRAllOddThirdTreeNormRatios (L₇ gravity2)
open MellinOddRRAllOddTreeNormRatios (gravity0 gravity1 L)
open MellinOddKKFirstRadialPublishedFactor (published)
open MellinOddKKFiniteTwistCutFrame (gravity)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKSpinningFreeNorm (spin)
open MellinOddRRAllOddSeventhTreeRatioData
noncomputable section

theorem actual_given (l:ℕ)
    (G3:spectrum 3 6 l=spectrum 3 0 l*MellinOddKKSixthRadialChargeThreePrimaryData.gain (2*l:ℕ))
    (G5:spectrum 5 5 l=spectrum 5 0 l*MellinOddKKFifthRadialChargeFivePrimaryData.gain (2*l:ℕ)):
    prediction 6 l=prediction 0 l*ratio (2*l:ℕ):=by
  rw [pred6,MellinOddRRAllOddTreeCut.zero,
    G3,G5,
    MellinOddKKFourthRadialChargeSevenPrimaryGain.actual,MellinOddRRAllOddChargeNineThirdTree.actual,MellinOddRRAllOddChargeElevenSecondTree.actual,
    MellinOddRRAllOddSeventhTreeLeading.first13,
    MellinOddRRAllOddTreeNormRatios.leading_actual,MellinOddRRAllOddThirdTreeNormRatios.leading_actual,
    MellinOddRRAllOddFourthTreeNormRatios.leading_actual,MellinOddRRAllOddFifthTreeNormRatios.leading_actual,
    MellinOddRRAllOddSixthTreeLeading.leading_actual,MellinOddRRAllOddSeventhTreeLeading.leading_actual,gravity0,gravity1,gravity2,gravity3,gravity4,gravity5,gravity6,
    MellinOddRRAllOddSeventhTreeNorm0.exact,MellinOddRRAllOddSeventhTreeNorm1.exact,MellinOddRRAllOddSeventhTreeNorm2.exact,MellinOddRRAllOddSeventhTreeNorm3.exact,MellinOddRRAllOddSeventhTreeNorm4.exact,MellinOddRRAllOddSeventhTreeNorm5.exact,MellinOddRRAllOddSeventhTreeNorm6.exact]
  rw [←coefficients (by positivity:0≤((2*l:ℕ):ℚ))]
  unfold term0 term1 term2 term3 term4 term5 term6
  simp only [div_eq_mul_inv,mul_inv_rev,mul_pow]
  ring

#print axioms actual_given
end
end AdS4CFT3.MellinOddRRAllOddSeventhTreeRatio
