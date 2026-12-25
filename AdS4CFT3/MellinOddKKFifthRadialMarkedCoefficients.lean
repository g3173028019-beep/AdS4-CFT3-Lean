import AdS4CFT3.MellinOddKKFifthRadialMarkedDifference0
import AdS4CFT3.MellinOddKKFifthRadialMarkedDifference1
import AdS4CFT3.MellinOddKKFifthRadialMarkedDifference2
import AdS4CFT3.MellinOddKKFifthRadialMarkedDifference3
import AdS4CFT3.MellinOddKKFifthRadialMarkedDifference4
import AdS4CFT3.MellinOddKKFifthRadialMarkedDifference5
import AdS4CFT3.MellinOddKKFifthRadialMarkedDifference6
import AdS4CFT3.MellinOddKKFifthRadialMarkedDifference7
import AdS4CFT3.MellinOddKKFifthRadialMarkedDifference8
import AdS4CFT3.MellinOddKKFifthRadialMarkedDifference9
import AdS4CFT3.MellinOddKKFifthRadialMarkedDifference10
/-! Actual fifth-depth marked coefficient for every available order. -/
namespace AdS4CFT3.MellinOddKKFifthRadialMarkedCoefficients
open MellinOddKKFifthRadialMarkedData
open MellinOddKKBandLimitedDescendant (coeff)
noncomputable section

theorem exact {J j:ℕ} (A:ℚ) (HJ:j≤J) (H:j≤10):
    coeff J 5 j A=closedCoeff A J j:=by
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
  rw [E]
  ring

#print axioms exact
end
end AdS4CFT3.MellinOddKKFifthRadialMarkedCoefficients
