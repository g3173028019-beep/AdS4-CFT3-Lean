import AdS4CFT3.MellinOddRRAllOddFourthShellClear0
import AdS4CFT3.MellinOddRRAllOddFourthShellClear1
import AdS4CFT3.MellinOddRRAllOddFourthShellClear2
import AdS4CFT3.MellinOddRRAllOddFourthShellClear3
import AdS4CFT3.MellinOddRRAllOddFourthShellClear4
import AdS4CFT3.MellinOddRRAllOddFourthShellClear5
import AdS4CFT3.MellinOddRRAllOddFourthShellClear6
import AdS4CFT3.MellinOddRRAllOddFourthShellClear7
import AdS4CFT3.MellinOddRRAllOddFourthShellClear8
import AdS4CFT3.MellinOddRRAllOddFourthShellClear9
import AdS4CFT3.MellinOddRRAllOddFourthShellClear10
/-! Independent exact subtraction of all nine τ13 physical ancestor terms. -/
namespace AdS4CFT3.MellinOddRRAllOddFourthShellBalance
open MellinOddRRAllOddFourthShellData
open MellinOddKKFirstRadialPublishedFactor (X Y)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
open MellinOddKKThirdRadialPrimaryFactor (X3 W3)
open MellinOddKKThirdRadialIntermediateShellForms (wave1 wave2)
open MellinOddRRAllOddSecondShellBalance (shapeShift)
open MellinOddRRAllOddThirdShellData (deltaOne)
noncomputable section

theorem balance {J:ℚ} (H:0≤J):
    term0 J-term1 J-term2 J-term3 J-term4 J-term5 J-term6 J-term7 J-term8 J-term9 J=term10 J:=by
  apply mul_left_cancel₀ (den_pos H).ne'
  simp only [mul_sub]
  rw [clear0 H,clear1 H,clear2 H,clear3 H,clear4 H,clear5 H,clear6 H,clear7 H,clear8 H,clear9 H,clear10 H]
  unfold num0 factor0 num1 factor1 num2 factor2 num3 factor3 num4 factor4 num5 factor5 num6 factor6 num7 factor7 num8 factor8 num9 factor9 num10 factor10
  ring

#print axioms balance
end
end AdS4CFT3.MellinOddRRAllOddFourthShellBalance
