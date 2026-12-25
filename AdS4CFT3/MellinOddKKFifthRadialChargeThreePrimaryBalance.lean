import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceClear0
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceClear1
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceClear2
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceClear3
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceClear4
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceClear5
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceClear6
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceClear7
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceClear8
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceClear9
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceClear10
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceClear11
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceClear12
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceClear13
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceClear14
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceClear15
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceClear16
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceClear17
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceClear18
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceClear19
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceClear20
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceClear21
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceClear22
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceClear23
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceClear24
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceClear25
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceClear26
/-! Complete exact physical charge-3, inward-5 primary residue algebra. -/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalance
open MellinOddKKFifthRadialChargeThreePrimaryBalanceData
open Finset
open MellinOddKKRelativeWeightShiftProducts (radialProduct spinProduct)
open MellinOddKKFirstRadialPublishedFactor (shiftA shiftJ angularDifference X Y)
open MellinOddKKSecondRadialPrimaryFactor (simplified)
open MellinOddKKThirdRadialPrimaryFactor (closed X3 W3)
open MellinOddKKThirdRadialIntermediateShellForms (wave1 wave2)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
open MellinOddKKFifthRadialChargeThreePrimaryData
noncomputable section

theorem raw_terms (J:ℚ):raw J=term0 J+term1 J+term2 J+term3 J+term4 J+term5 J:=by
  unfold raw MellinOddKKFifthRadialClosedSource.reducedFive term0 term1 term2 term3 term4 term5
  norm_num
  ring

theorem ancestor_terms (J:ℚ):(∑i∈range 5,∑k∈range (5-i+1),ancestor J i k)=
    term6 J+term7 J+term8 J+term9 J+term10 J+term11 J+term12 J+term13 J+term14 J+term15 J+term16 J+term17 J+term18 J+term19 J+term20 J+term21 J+term22 J+term23 J+term24 J+term25 J:=by
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  unfold term6 term7 term8 term9 term10 term11 term12 term13 term14 term15 term16 term17 term18 term19 term20 term21 term22 term23 term24 term25
  ring

theorem balance {J:ℚ} (H:0≤J):residue J=gain J*headRatio J:=by
  change residue J=term26 J
  apply mul_left_cancel₀ (den_pos H).ne'
  unfold residue
  rw [raw_terms,ancestor_terms]
  simp only [mul_add,mul_sub]
  rw [clear0 H,clear1 H,clear2 H,clear3 H,clear4 H,clear5 H,clear6 H,clear7 H,clear8 H,clear9 H,clear10 H,clear11 H,clear12 H,clear13 H,clear14 H,clear15 H,clear16 H,clear17 H,clear18 H,clear19 H,clear20 H,clear21 H,clear22 H,clear23 H,clear24 H,clear25 H,clear26 H]
  unfold num0 factor0 num1 factor1 num2 factor2 num3 factor3 num4 factor4 num5 factor5 num6 factor6 num7 factor7 num8 factor8 num9 factor9 num10 factor10 num11 factor11 num12 factor12 num13 factor13 num14 factor14 num15 factor15 num16 factor16 num17 factor17 num18 factor18 num19 factor19 num20 factor20 num21 factor21 num22 factor22 num23 factor23 num24 factor24 num25 factor25 num26 factor26
  ring

#print axioms balance
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalance
