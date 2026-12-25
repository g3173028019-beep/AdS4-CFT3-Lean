import AdS4CFT3.MellinOddRRAllOddFourthTreeRatioClear0
import AdS4CFT3.MellinOddRRAllOddFourthTreeRatioClear1
import AdS4CFT3.MellinOddRRAllOddFourthTreeRatioClear2
import AdS4CFT3.MellinOddRRAllOddFourthTreeRatioClear3
/-! Exact sum of the four independent actual tree weights at τ13. -/
namespace AdS4CFT3.MellinOddRRAllOddFourthTreeRatioData
open MellinOddRRAllOddFourthTreeNormRatios (N₀ N₁ N₂ N₃ L₉)
open MellinOddRRAllOddThirdTreeNormRatios (L₇)
open MellinOddRRAllOddTreeNormRatios (L)
open MellinOddKKFirstRadialPublishedFactor (published)
noncomputable section

theorem coefficients {J:ℚ} (H:0≤J):term0 J+term1 J+term2 J+term3 J=ratio J:=by
  apply mul_left_cancel₀ (den_pos H).ne'
  simp only [mul_add]
  rw [clear0 H,clear1 H,clear2 H,clear3 H,clearFinal H]
  unfold num0 factor0 num1 factor1 num2 factor2 num3 factor3 poly
  ring

#print axioms coefficients
end
end AdS4CFT3.MellinOddRRAllOddFourthTreeRatioData
