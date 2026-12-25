import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceClear0
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceClear1
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceClear2
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceClear3
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceClear4
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceClear5
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceClear6
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceClear7
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceClear8
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceClear9
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceClear10
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceClear11
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceClear12
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceClear13
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceClear14
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceClear15
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceClear16
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceClear17
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceClear18
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceClear19
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceClear20
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceClear21
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceClear22
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceClear23
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceClear24
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceClear25
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceClear26
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceClear27
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceClear28
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceClear29
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceClear30
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceClear31
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceClear32
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceClear33
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceClear34
/-! Complete exact physical charge-3, inward-6 primary residue algebra. -/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalance
open MellinOddKKSixthRadialChargeThreePrimaryBalanceData
open Finset
open MellinOddKKRelativeWeightShiftProducts (radialProduct spinProduct)
open MellinOddKKFirstRadialPublishedFactor (shiftA shiftJ angularDifference X Y)
open MellinOddKKSecondRadialPrimaryFactor (simplified)
open MellinOddKKThirdRadialPrimaryFactor (closed X3 W3)
open MellinOddKKThirdRadialIntermediateShellForms (wave1 wave2)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
open MellinOddKKSixthRadialChargeThreePrimaryData
noncomputable section

theorem raw_terms (J:ℚ):raw J=term0 J+term1 J+term2 J+term3 J+term4 J+term5 J+term6 J:=by
  unfold raw MellinOddKKSixthRadialClosedSource.reducedSix term0 term1 term2 term3 term4 term5 term6
  norm_num
  ring

theorem ancestor_terms (J:ℚ):(∑i∈range 6,∑k∈range (6-i+1),ancestor J i k)=
    term7 J+term8 J+term9 J+term10 J+term11 J+term12 J+term13 J+term14 J+term15 J+term16 J+term17 J+term18 J+term19 J+term20 J+term21 J+term22 J+term23 J+term24 J+term25 J+term26 J+term27 J+term28 J+term29 J+term30 J+term31 J+term32 J+term33 J:=by
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  unfold term7 term8 term9 term10 term11 term12 term13 term14 term15 term16 term17 term18 term19 term20 term21 term22 term23 term24 term25 term26 term27 term28 term29 term30 term31 term32 term33
  ring

theorem balance {J:ℚ} (H:0≤J):residue J=gain J*headRatio J:=by
  change residue J=term34 J
  apply mul_left_cancel₀ (den_pos H).ne'
  unfold residue
  rw [raw_terms,ancestor_terms]
  simp only [mul_add,mul_sub]
  rw [clear0 H,clear1 H,clear2 H,clear3 H,clear4 H,clear5 H,clear6 H,clear7 H,clear8 H,clear9 H,clear10 H,clear11 H,clear12 H,clear13 H,clear14 H,clear15 H,clear16 H,clear17 H,clear18 H,clear19 H,clear20 H,clear21 H,clear22 H,clear23 H,clear24 H,clear25 H,clear26 H,clear27 H,clear28 H,clear29 H,clear30 H,clear31 H,clear32 H,clear33 H,clear34 H]
  unfold num0 factor0 num1 factor1 num2 factor2 num3 factor3 num4 factor4 num5 factor5 num6 factor6 num7 factor7 num8 factor8 num9 factor9 num10 factor10 num11 factor11 num12 factor12 num13 factor13 num14 factor14 num15 factor15 num16 factor16 num17 factor17 num18 factor18 num19 factor19 num20 factor20 num21 factor21 num22 factor22 num23 factor23 num24 factor24 num25 factor25 num26 factor26 num27 factor27 num28 factor28 num29 factor29 num30 factor30 num31 factor31 num32 factor32 num33 factor33 num34 factor34
  ring

#print axioms balance
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalance
