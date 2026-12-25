import AdS4CFT3.MellinOddRRAllOddFifthTreeRatioSum
import AdS4CFT3.MellinOddKKFourthRadialChargeThreePrimaryGain
/-!
# Independent five true charge channels of the τ15 tree cut

Their squared tree insertions and actual free spinning Gram
norms give a single relative rational expression. No RR
source-derived coefficient is used as an input.
-/
namespace AdS4CFT3.MellinOddRRAllOddFifthTreeRatio
open Finset
open MellinOddRRAllOddTreeCut (prediction vertex)
open MellinOddRRAllOddFifthTreeNormRatios (L₁₁ N₀ N₁ N₂ N₃ N₄ gravity4)
open MellinOddRRAllOddFourthTreeNormRatios (L₉ gravity3)
open MellinOddRRAllOddThirdTreeNormRatios (L₇ gravity2)
open MellinOddRRAllOddTreeNormRatios (gravity0 gravity1 L)
open MellinOddKKFirstRadialPublishedFactor (published)
open MellinOddKKFiniteTwistCutFrame (gravity)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKSpinningFreeNorm (spin)
open MellinOddRRAllOddFifthTreeRatioData (ratio term0 term1 term2 term3 term4)
noncomputable section

theorem pred4 (l:ℕ):prediction 4 l=
    2*((gravity 0*spectrum 3 4 l)^2/spin 4 0 (2*l)+
      (gravity 1*spectrum 5 3 l)^2/spin 4 1 (2*l)+
      (gravity 2*spectrum 7 2 l)^2/spin 4 2 (2*l)+
      (gravity 3*spectrum 9 1 l)^2/spin 4 3 (2*l)+
      (gravity 4*spectrum 11 0 l)^2/spin 4 4 (2*l)):=by
  unfold prediction vertex
  norm_num only [sum_range_succ,sum_range_zero,zero_add]

theorem first9 (l:ℕ):spectrum 9 1 l=spectrum 9 0 l*published (2*l:ℕ) 9:=by
  have H:=MellinOddKKAllSpinFirstInward.actual 9 l (by norm_num)
  norm_num only [Nat.cast_ofNat] at H
  exact H

theorem actual (l:ℕ):prediction 4 l=prediction 0 l*ratio (2*l:ℕ):=by
  rw [pred4,MellinOddRRAllOddTreeCut.zero,
    MellinOddKKFourthRadialChargeThreePrimaryGain.actual,MellinOddRRAllOddChargeFiveThirdTree.actual,
    MellinOddRRAllOddChargeSevenSecondTree.actual,first9,
    MellinOddRRAllOddTreeNormRatios.leading_actual,MellinOddRRAllOddThirdTreeNormRatios.leading_actual,
    MellinOddRRAllOddFourthTreeNormRatios.leading_actual,MellinOddRRAllOddFifthTreeNormRatios.leading_actual,
    gravity0,gravity1,gravity2,gravity3,gravity4,
    MellinOddRRAllOddFifthTreeNormRatios.spin40,MellinOddRRAllOddFifthTreeNormRatios.spin41,
    MellinOddRRAllOddFifthTreeNormRatios.spin42,MellinOddRRAllOddFifthTreeNormRatios.spin43,
    MellinOddRRAllOddFifthTreeNormRatios.spin44]
  rw [←MellinOddRRAllOddFifthTreeRatioData.coefficients (by positivity:0≤((2*l:ℕ):ℚ))]
  unfold term0 term1 term2 term3 term4
  simp only [div_eq_mul_inv,mul_inv_rev,mul_pow]
  ring

#print axioms actual
end
end AdS4CFT3.MellinOddRRAllOddFifthTreeRatio
