import AdS4CFT3.MellinOddRRAllOddFourthTreeRatioSum
/-!
# True τ13 tree prediction readout at every even spin

Apply the four independent original mixed tree coefficients
alongside their exact spinning free norms. The rational sum
has the same units as the τ7 single-charge prediction.
-/
namespace AdS4CFT3.MellinOddRRAllOddFourthTreeRatio
open Finset
open MellinOddRRAllOddTreeCut (prediction vertex)
open MellinOddRRAllOddFourthTreeNormRatios (L₉ N₀ N₁ N₂ N₃ gravity3)
open MellinOddRRAllOddThirdTreeNormRatios (L₇ gravity2)
open MellinOddRRAllOddTreeNormRatios (gravity0 gravity1 L)
open MellinOddKKFirstRadialPublishedFactor (published)
open MellinOddKKFiniteTwistCutFrame (gravity)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKSpinningFreeNorm (spin)
open MellinOddRRAllOddFourthTreeRatioData (ratio term0 term1 term2 term3)
noncomputable section

theorem pred3 (l:ℕ):prediction 3 l=
    2*((gravity 0*spectrum 3 3 l)^2/spin 3 0 (2*l)+
      (gravity 1*spectrum 5 2 l)^2/spin 3 1 (2*l)+
      (gravity 2*spectrum 7 1 l)^2/spin 3 2 (2*l)+
      (gravity 3*spectrum 9 0 l)^2/spin 3 3 (2*l)):=by
  unfold prediction vertex
  norm_num only [sum_range_succ,sum_range_zero,zero_add]

theorem first7 (l:ℕ):spectrum 7 1 l=spectrum 7 0 l*published (2*l:ℕ) 7:=by
  have H:=MellinOddKKAllSpinFirstInward.actual 7 l (by norm_num)
  norm_num only [Nat.cast_ofNat] at H
  exact H

theorem actual (l:ℕ):prediction 3 l=prediction 0 l*ratio (2*l:ℕ):=by
  rw [pred3,MellinOddRRAllOddTreeCut.zero,
    MellinOddRRAllOddChargeThreeThirdTree.actual,MellinOddRRAllOddChargeFiveSecondTree.actual,first7,
    MellinOddRRAllOddTreeNormRatios.leading_actual,MellinOddRRAllOddThirdTreeNormRatios.leading_actual,
    MellinOddRRAllOddFourthTreeNormRatios.leading_actual,gravity0,gravity1,gravity2,gravity3,
    MellinOddRRAllOddFourthTreeNormRatios.spin30,MellinOddRRAllOddFourthTreeNormRatios.spin31,
    MellinOddRRAllOddFourthTreeNormRatios.spin32,MellinOddRRAllOddFourthTreeNormRatios.spin33]
  rw [←MellinOddRRAllOddFourthTreeRatioData.coefficients (by positivity:0≤((2*l:ℕ):ℚ))]
  unfold term0 term1 term2 term3
  simp only [div_eq_mul_inv,mul_inv_rev,mul_pow]
  ring

#print axioms actual
end
end AdS4CFT3.MellinOddRRAllOddFourthTreeRatio
