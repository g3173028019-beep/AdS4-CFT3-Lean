import AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryBalanceClear0
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryBalanceClear1
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryBalanceClear2
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryBalanceClear3
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryBalanceClear4
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryBalanceClear5
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryBalanceClear6
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryBalanceClear7
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryBalanceClear8
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryBalanceClear9
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryBalanceClear10
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryBalanceClear11
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryBalanceClear12
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryBalanceClear13
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryBalanceClear14
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryBalanceClear15
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryBalanceClear16
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryBalanceClear17
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryBalanceClear18
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryBalanceClear19
/-! Complete exact physical charge-7, inward-4 primary residue algebra. -/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryBalance
open MellinOddKKFourthRadialChargeSevenPrimaryBalanceData
open Finset
open MellinOddKKRelativeWeightShiftProducts (radialProduct spinProduct)
open MellinOddKKFirstRadialPublishedFactor (shiftA shiftJ angularDifference X Y)
open MellinOddKKSecondRadialPrimaryFactor (simplified)
open MellinOddKKThirdRadialPrimaryFactor (closed X3 W3)
open MellinOddKKThirdRadialIntermediateShellForms (wave1 wave2)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
open MellinOddKKFourthRadialChargeSevenPrimaryData
noncomputable section

theorem raw_terms (J:ℚ):raw J=term0 J+term1 J+term2 J+term3 J+term4 J:=by
  unfold raw MellinOddKKFourthRadialClosedSource.reducedFour term0 term1 term2 term3 term4
  norm_num
  ring

theorem ancestor_terms (J:ℚ):(∑i∈range 4,∑k∈range (4-i+1),ancestor J i k)=
    term5 J+term6 J+term7 J+term8 J+term9 J+term10 J+term11 J+term12 J+term13 J+term14 J+term15 J+term16 J+term17 J+term18 J:=by
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  unfold term5 term6 term7 term8 term9 term10 term11 term12 term13 term14 term15 term16 term17 term18
  ring

theorem balance {J:ℚ} (H:0≤J):residue J=gain J*headRatio J:=by
  change residue J=term19 J
  apply mul_left_cancel₀ (den_pos H).ne'
  unfold residue
  rw [raw_terms,ancestor_terms]
  simp only [mul_add,mul_sub]
  rw [clear0 H,clear1 H,clear2 H,clear3 H,clear4 H,clear5 H,clear6 H,clear7 H,clear8 H,clear9 H,clear10 H,clear11 H,clear12 H,clear13 H,clear14 H,clear15 H,clear16 H,clear17 H,clear18 H,clear19 H]
  unfold num0 factor0 num1 factor1 num2 factor2 num3 factor3 num4 factor4 num5 factor5 num6 factor6 num7 factor7 num8 factor8 num9 factor9 num10 factor10 num11 factor11 num12 factor12 num13 factor13 num14 factor14 num15 factor15 num16 factor16 num17 factor17 num18 factor18 num19 factor19
  ring

#print axioms balance
end
end AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryBalance
