import AdS4CFT3.MellinOddRRAllOddFifthTreeRatioClear0
import AdS4CFT3.MellinOddRRAllOddFifthTreeRatioClear1
import AdS4CFT3.MellinOddRRAllOddFifthTreeRatioClear2
import AdS4CFT3.MellinOddRRAllOddFifthTreeRatioClear3
import AdS4CFT3.MellinOddRRAllOddFifthTreeRatioClear4
/-! Exact sum of all five actual independent τ15 tree insertions. -/
namespace AdS4CFT3.MellinOddRRAllOddFifthTreeRatioData
open MellinOddRRAllOddFifthTreeNormRatios (N₀ N₁ N₂ N₃ N₄ L₁₁)
open MellinOddRRAllOddFourthTreeNormRatios (L₉)
open MellinOddRRAllOddThirdTreeNormRatios (L₇)
open MellinOddRRAllOddTreeNormRatios (L)
open MellinOddKKFirstRadialPublishedFactor (published)
noncomputable section

theorem coefficients {J:ℚ} (H:0≤J):term0 J+term1 J+term2 J+term3 J+term4 J=ratio J:=by
  apply mul_left_cancel₀ (den_pos H).ne'
  simp only [mul_add]
  rw [clear0 H,clear1 H,clear2 H,clear3 H,clear4 H,clearFinal H]
  unfold num0 factor0 num1 factor1 num2 factor2 num3 factor3 num4 factor4 poly
  ring

#print axioms coefficients
end
end AdS4CFT3.MellinOddRRAllOddFifthTreeRatioData
