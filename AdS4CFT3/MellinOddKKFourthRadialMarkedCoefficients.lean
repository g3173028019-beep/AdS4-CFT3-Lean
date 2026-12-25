import AdS4CFT3.MellinOddKKFourthRadialMarkedDifference0
import AdS4CFT3.MellinOddKKFourthRadialMarkedDifference1
import AdS4CFT3.MellinOddKKFourthRadialMarkedDifference2
import AdS4CFT3.MellinOddKKFourthRadialMarkedDifference3
import AdS4CFT3.MellinOddKKFourthRadialMarkedDifference4
import AdS4CFT3.MellinOddKKFourthRadialMarkedDifference5
import AdS4CFT3.MellinOddKKFourthRadialMarkedDifference6
import AdS4CFT3.MellinOddKKFourthRadialMarkedDifference7
import AdS4CFT3.MellinOddKKFourthRadialMarkedDifference8
/-! Actual fourth-depth marked coefficient for every available order. -/
namespace AdS4CFT3.MellinOddKKFourthRadialMarkedCoefficients
open MellinOddKKFourthRadialMarkedData
open MellinOddKKBandLimitedDescendant (coeff)
noncomputable section

theorem exact {J j:ℕ} (A:ℚ) (HJ:j≤J) (H:j≤8):
    coeff J 4 j A=closedCoeff A J j:=by
  unfold coeff closedCoeff
  rw [delta_exact,choose_cast HJ]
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
  rw [E]
  ring

#print axioms exact
end
end AdS4CFT3.MellinOddKKFourthRadialMarkedCoefficients
