import AdS4CFT3.MellinOddRRAllOddSixthTreeRatioClear0
import AdS4CFT3.MellinOddRRAllOddSixthTreeRatioClear1
import AdS4CFT3.MellinOddRRAllOddSixthTreeRatioClear2
import AdS4CFT3.MellinOddRRAllOddSixthTreeRatioClear3
import AdS4CFT3.MellinOddRRAllOddSixthTreeRatioClear4
import AdS4CFT3.MellinOddRRAllOddSixthTreeRatioClear5
/-! Exact sum of all six independent physical charge contributions. -/
namespace AdS4CFT3.MellinOddRRAllOddSixthTreeRatioData
open MellinOddRRAllOddSixthTreeLeading (L₁₃)
open MellinOddRRAllOddFifthTreeNormRatios (L₁₁)
open MellinOddRRAllOddFourthTreeNormRatios (L₉)
open MellinOddRRAllOddThirdTreeNormRatios (L₇)
open MellinOddRRAllOddTreeNormRatios (L)
open MellinOddKKFirstRadialPublishedFactor (published)
noncomputable section

theorem coefficients {J:ℚ} (H:0≤J):term0 J+term1 J+term2 J+term3 J+term4 J+term5 J=ratio J:=by
  apply mul_left_cancel₀ (den_pos H).ne'
  simp only [mul_add]
  rw [clear0 H,clear1 H,clear2 H,clear3 H,clear4 H,clear5 H,clearFinal H]
  unfold num0 factor0 num1 factor1 num2 factor2 num3 factor3 num4 factor4 num5 factor5
  ring

#print axioms coefficients
end
end AdS4CFT3.MellinOddRRAllOddSixthTreeRatioData
