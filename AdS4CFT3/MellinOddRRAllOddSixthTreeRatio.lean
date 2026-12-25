import AdS4CFT3.MellinOddRRAllOddSixthTreeRatioSum
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryGain
import AdS4CFT3.MellinOddKKFourthRadialChargeFivePrimaryGain
import AdS4CFT3.MellinOddRRAllOddFifthTreeRatio
/-!
# Actual independent six-charge tree cut of Mellin s17 / physical τ13

All six true absolute tree insertions and free spinning Gram
norms enter the square sum. Restore the original independent
leading normalization; the RR source is not used as a premise.
-/
namespace AdS4CFT3.MellinOddRRAllOddSixthTreeRatio
open Finset
open MellinOddRRAllOddTreeCut (prediction vertex)
open MellinOddRRAllOddSixthTreeLeading (L₁₃ gravity5)
open MellinOddRRAllOddFifthTreeNormRatios (L₁₁ gravity4)
open MellinOddRRAllOddFourthTreeNormRatios (L₉ gravity3)
open MellinOddRRAllOddThirdTreeNormRatios (L₇ gravity2)
open MellinOddRRAllOddTreeNormRatios (gravity0 gravity1 L)
open MellinOddKKFirstRadialPublishedFactor (published)
open MellinOddKKFiniteTwistCutFrame (gravity)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKSpinningFreeNorm (spin)
open MellinOddRRAllOddSixthTreeRatioData
noncomputable section

theorem pred5 (l:ℕ):prediction 5 l=
    2*((gravity 0*spectrum 3 5 l)^2/spin 5 0 (2*l)+
      (gravity 1*spectrum 5 4 l)^2/spin 5 1 (2*l)+
      (gravity 2*spectrum 7 3 l)^2/spin 5 2 (2*l)+
      (gravity 3*spectrum 9 2 l)^2/spin 5 3 (2*l)+
      (gravity 4*spectrum 11 1 l)^2/spin 5 4 (2*l)+
      (gravity 5*spectrum 13 0 l)^2/spin 5 5 (2*l)):=by
  unfold prediction vertex
  norm_num only [sum_range_succ,sum_range_zero,zero_add]

theorem actual (l:ℕ):prediction 5 l=prediction 0 l*ratio (2*l:ℕ):=by
  rw [pred5,MellinOddRRAllOddTreeCut.zero,
    MellinOddKKFifthRadialChargeThreePrimaryGain.actual,MellinOddKKFourthRadialChargeFivePrimaryGain.actual,
    MellinOddRRAllOddChargeSevenThirdTree.actual,MellinOddRRAllOddChargeNineSecondTree.actual,
    MellinOddRRAllOddSixthTreeLeading.first11,
    MellinOddRRAllOddTreeNormRatios.leading_actual,MellinOddRRAllOddThirdTreeNormRatios.leading_actual,
    MellinOddRRAllOddFourthTreeNormRatios.leading_actual,MellinOddRRAllOddFifthTreeNormRatios.leading_actual,
    MellinOddRRAllOddSixthTreeLeading.leading_actual,gravity0,gravity1,gravity2,gravity3,gravity4,gravity5,
    MellinOddRRAllOddSixthTreeNorm0.exact,MellinOddRRAllOddSixthTreeNorm1.exact,MellinOddRRAllOddSixthTreeNorm2.exact,MellinOddRRAllOddSixthTreeNorm3.exact,MellinOddRRAllOddSixthTreeNorm4.exact,MellinOddRRAllOddSixthTreeNorm5.exact]
  rw [←coefficients (by positivity:0≤((2*l:ℕ):ℚ))]
  unfold term0 term1 term2 term3 term4 term5
  simp only [div_eq_mul_inv,mul_inv_rev,mul_pow]
  ring

#print axioms actual
end
end AdS4CFT3.MellinOddRRAllOddSixthTreeRatio
