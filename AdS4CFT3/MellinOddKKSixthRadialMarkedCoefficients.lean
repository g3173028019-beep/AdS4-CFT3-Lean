import AdS4CFT3.MellinOddKKSixthRadialMarkedDifference0
import AdS4CFT3.MellinOddKKSixthRadialMarkedDifference1
import AdS4CFT3.MellinOddKKSixthRadialMarkedDifference2
import AdS4CFT3.MellinOddKKSixthRadialMarkedDifference3
import AdS4CFT3.MellinOddKKSixthRadialMarkedDifference4
import AdS4CFT3.MellinOddKKSixthRadialMarkedDifference5
import AdS4CFT3.MellinOddKKSixthRadialMarkedDifference6
import AdS4CFT3.MellinOddKKSixthRadialMarkedDifference7
import AdS4CFT3.MellinOddKKSixthRadialMarkedDifference8
import AdS4CFT3.MellinOddKKSixthRadialMarkedDifference9
import AdS4CFT3.MellinOddKKSixthRadialMarkedDifference10
import AdS4CFT3.MellinOddKKSixthRadialMarkedDifference11
import AdS4CFT3.MellinOddKKSixthRadialMarkedDifference12
/-! Actual sixth-depth marked coefficient for every available order. -/
namespace AdS4CFT3.MellinOddKKSixthRadialMarkedCoefficients
open MellinOddKKSixthRadialMarkedData
open MellinOddKKBandLimitedDescendant (coeff)
noncomputable section

theorem exact {J j:ℕ} (A:ℚ) (HJ:j≤J) (H:j≤12):
    coeff J 6 j A=closedCoeff A J j:=by
  unfold coeff closedCoeff
  rw [delta_exact,MellinOddKKFourthRadialMarkedData.choose_cast HJ]
  have E:momentNumerator A J j=diffNum A J j:=by
    interval_cases j
    · exact diff0 A J
    · exact diff1 A J
    · exact diff2 A J
    · exact diff3 A J
    · exact diff4 A J
    · exact diff5 A J
    · exact diff6 A J
    · exact diff7 A J
    · exact diff8 A J
    · exact diff9 A J
    · exact diff10 A J
    · exact diff11 A J
    · exact diff12 A J
  rw [E]
  ring

#print axioms exact
end
end AdS4CFT3.MellinOddKKSixthRadialMarkedCoefficients
