import AdS4CFT3.MellinOddRRAllOddThirdShellClear0
import AdS4CFT3.MellinOddRRAllOddThirdShellClear1
import AdS4CFT3.MellinOddRRAllOddThirdShellClear2
import AdS4CFT3.MellinOddRRAllOddThirdShellClear3
import AdS4CFT3.MellinOddRRAllOddThirdShellClear4
import AdS4CFT3.MellinOddRRAllOddThirdShellClear5
import AdS4CFT3.MellinOddRRAllOddThirdShellClear6
/-!
# Exact equality of actual τ11 RR subtracted spin and independent tree cut

Each of the six raw/descendant terms is evaluated independently;
the seventh is the normalized, independently measured three-charge
tree cut. All algebra is on the same original physical spin domain.
-/
namespace AdS4CFT3.MellinOddRRAllOddThirdShellBalance
open MellinOddRRAllOddThirdShellData
open MellinOddKKFirstRadialPublishedFactor (X Y)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
open MellinOddRRAllOddSecondShellBalance (shapeShift)
noncomputable section

theorem balance_terms {J:ℚ} (H:0≤J):
    term0 J-term1 J-term2 J-term3 J-term4 J-term5 J=term6 J:=by
  apply mul_left_cancel₀ (den_pos H).ne'
  simp only [mul_sub]
  rw [clear0 H,clear1 H,clear2 H,clear3 H,clear4 H,clear5 H,clear6 H]
  unfold num0 factor0 num1 factor1 num2 factor2 num3 factor3 num4 factor4 num5 factor5 num6 factor6
  ring

theorem balance {J:ℚ} (H:0≤J):
    MellinOddRRAllOddThirdRawRatio.ratio J-highest (7/2) J-
      shapeShift J*middle (7/2) (J+2)-shapeShift J*shapeShift (J+2)*lowest (J+4)-
      deltaOne J*X (9/2) J-shapeShift J*deltaOne (J+2)*Y (J+2)=
        MellinOddRRAllOddChargeThreeSecondTree.headRatio J*MellinOddRRAllOddThirdTreeRatio.ratio J:=by
  exact balance_terms H

#print axioms balance
end
end AdS4CFT3.MellinOddRRAllOddThirdShellBalance
