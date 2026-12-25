import AdS4CFT3.MellinOddRRAllOddFifthShellClear0
import AdS4CFT3.MellinOddRRAllOddFifthShellClear1
import AdS4CFT3.MellinOddRRAllOddFifthShellClear2
import AdS4CFT3.MellinOddRRAllOddFifthShellClear3
import AdS4CFT3.MellinOddRRAllOddFifthShellClear4
import AdS4CFT3.MellinOddRRAllOddFifthShellClear5
import AdS4CFT3.MellinOddRRAllOddFifthShellClear6
import AdS4CFT3.MellinOddRRAllOddFifthShellClear7
import AdS4CFT3.MellinOddRRAllOddFifthShellClear8
import AdS4CFT3.MellinOddRRAllOddFifthShellClear9
import AdS4CFT3.MellinOddRRAllOddFifthShellClear10
import AdS4CFT3.MellinOddRRAllOddFifthShellClear11
import AdS4CFT3.MellinOddRRAllOddFifthShellClear12
import AdS4CFT3.MellinOddRRAllOddFifthShellClear13
import AdS4CFT3.MellinOddRRAllOddFifthShellClear14
import AdS4CFT3.MellinOddRRAllOddFifthShellClear15
/-! Exact true τ15 RR residual equality against the independent tree cut. -/
namespace AdS4CFT3.MellinOddRRAllOddFifthShellBalance
open MellinOddRRAllOddFifthShellData
open Finset
open MellinOddRRAllOddSecondShellBalance (shapeShift)
open MellinOddRRAllOddThirdShellData (deltaOne)
open MellinOddRRAllOddFourthShellData (deltaTwo)
open MellinOddKKFourthRadialChargeThreePrimaryData (wave)
open MellinOddKKFourthRadialChargeThreePrimaryParts
noncomputable section

theorem ancestor_terms (J:ℚ):(∑i∈range 4,∑k∈range (4-i+1),ancestor J i k)=
    term1 J+term2 J+term3 J+term4 J+term5 J+term6 J+term7 J+term8 J+term9 J+term10 J+term11 J+term12 J+term13 J+term14 J:=by
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  unfold term1 term2 term3 term4 term5 term6 term7 term8 term9 term10 term11 term12 term13 term14
  ring

theorem balance {J:ℚ} (H:0≤J):MellinOddRRAllOddFifthShellData.residual J=
    MellinOddKKFourthRadialChargeThreePrimaryData.headRatio J*MellinOddRRAllOddFifthTreeRatioData.ratio J:=by
  change MellinOddRRAllOddFifthShellData.residual J=term15 J
  apply mul_left_cancel₀ (den_pos H).ne'
  unfold MellinOddRRAllOddFifthShellData.residual
  rw [ancestor_terms]
  change den J*(term0 J-_) = _
  simp only [mul_sub,mul_add]
  rw [clear0 H,clear1 H,clear2 H,clear3 H,clear4 H,clear5 H,clear6 H,clear7 H,clear8 H,clear9 H,clear10 H,clear11 H,clear12 H,clear13 H,clear14 H,clear15 H]
  unfold num0 factor0 num1 factor1 num2 factor2 num3 factor3 num4 factor4 num5 factor5 num6 factor6 num7 factor7 num8 factor8 num9 factor9 num10 factor10 num11 factor11 num12 factor12 num13 factor13 num14 factor14 num15 factor15
  ring

#print axioms balance
end
end AdS4CFT3.MellinOddRRAllOddFifthShellBalance
