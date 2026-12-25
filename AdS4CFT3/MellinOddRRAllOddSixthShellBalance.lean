import AdS4CFT3.MellinOddRRAllOddSixthShellClear0
import AdS4CFT3.MellinOddRRAllOddSixthShellClear1
import AdS4CFT3.MellinOddRRAllOddSixthShellClear2
import AdS4CFT3.MellinOddRRAllOddSixthShellClear3
import AdS4CFT3.MellinOddRRAllOddSixthShellClear4
import AdS4CFT3.MellinOddRRAllOddSixthShellClear5
import AdS4CFT3.MellinOddRRAllOddSixthShellClear6
import AdS4CFT3.MellinOddRRAllOddSixthShellClear7
import AdS4CFT3.MellinOddRRAllOddSixthShellClear8
import AdS4CFT3.MellinOddRRAllOddSixthShellClear9
import AdS4CFT3.MellinOddRRAllOddSixthShellClear10
import AdS4CFT3.MellinOddRRAllOddSixthShellClear11
import AdS4CFT3.MellinOddRRAllOddSixthShellClear12
import AdS4CFT3.MellinOddRRAllOddSixthShellClear13
import AdS4CFT3.MellinOddRRAllOddSixthShellClear14
import AdS4CFT3.MellinOddRRAllOddSixthShellClear15
import AdS4CFT3.MellinOddRRAllOddSixthShellClear16
import AdS4CFT3.MellinOddRRAllOddSixthShellClear17
import AdS4CFT3.MellinOddRRAllOddSixthShellClear18
import AdS4CFT3.MellinOddRRAllOddSixthShellClear19
import AdS4CFT3.MellinOddRRAllOddSixthShellClear20
import AdS4CFT3.MellinOddRRAllOddSixthShellClear21
/-! Exact literal s17 physical RR residual equality against independent six-charge cut. -/
namespace AdS4CFT3.MellinOddRRAllOddSixthShellBalance
open MellinOddRRAllOddSixthShellData
open Finset
open MellinOddRRAllOddFifthShellData (shapeProduct shapeNum shapeDen shape_frac)
open MellinOddRRAllOddSecondShellBalance (shapeShift)
open MellinOddRRAllOddThirdShellData (deltaOne)
open MellinOddRRAllOddFourthShellData (deltaTwo)
open MellinOddKKFifthRadialChargeThreePrimaryData (wave)
open MellinOddKKFifthRadialChargeThreePrimaryParts
noncomputable section

theorem ancestor_terms (J:ℚ):(∑i∈range 5,∑k∈range (5-i+1),ancestor J i k)=
    term1 J+term2 J+term3 J+term4 J+term5 J+term6 J+term7 J+term8 J+term9 J+term10 J+term11 J+term12 J+term13 J+term14 J+term15 J+term16 J+term17 J+term18 J+term19 J+term20 J:=by
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  unfold term1 term2 term3 term4 term5 term6 term7 term8 term9 term10 term11 term12 term13 term14 term15 term16 term17 term18 term19 term20
  ring

theorem balance {J:ℚ} (H:0≤J):MellinOddRRAllOddSixthShellData.residual J=MellinOddKKFifthRadialChargeThreePrimaryData.headRatio J*MellinOddRRAllOddSixthTreeRatioData.ratio J:=by
  change residual J=term21 J
  apply mul_left_cancel₀ (den_pos H).ne'
  unfold MellinOddRRAllOddSixthShellData.residual
  rw [ancestor_terms]
  change den J*(term0 J-_)=_
  simp only [mul_sub,mul_add]
  rw [clear0 H,clear1 H,clear2 H,clear3 H,clear4 H,clear5 H,clear6 H,clear7 H,clear8 H,clear9 H,clear10 H,clear11 H,clear12 H,clear13 H,clear14 H,clear15 H,clear16 H,clear17 H,clear18 H,clear19 H,clear20 H,clear21 H]
  unfold num0 factor0 num1 factor1 num2 factor2 num3 factor3 num4 factor4 num5 factor5 num6 factor6 num7 factor7 num8 factor8 num9 factor9 num10 factor10 num11 factor11 num12 factor12 num13 factor13 num14 factor14 num15 factor15 num16 factor16 num17 factor17 num18 factor18 num19 factor19 num20 factor20 num21 factor21
  ring

#print axioms balance
end
end AdS4CFT3.MellinOddRRAllOddSixthShellBalance
