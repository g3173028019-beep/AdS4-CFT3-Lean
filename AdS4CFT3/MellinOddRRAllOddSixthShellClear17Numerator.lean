import AdS4CFT3.MellinOddRRAllOddSixthShellClear17Polynomial
import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddRRAllOddSixthShellData
/-! Exact original s17 RR optical residual contribution 17. -/
namespace AdS4CFT3.MellinOddRRAllOddSixthShellData
open MellinOddKKFifthRadialChargeThreePrimaryParts
open Finset
open MellinOddRRAllOddFifthShellData (shapeProduct shapeNum shapeDen shape_frac)
open MellinOddRRAllOddSecondShellBalance (shapeShift)
open MellinOddRRAllOddThirdShellData (deltaOne)
open MellinOddRRAllOddFourthShellData (deltaTwo)
open MellinOddKKFifthRadialChargeThreePrimaryData (wave)
open MellinOddKKFifthRadialChargeThreePrimaryParts
noncomputable section

theorem numFactor17 (J:ℚ):rawNum17 J=num17 J*cancel17 J:=by
  have S:shapeNum J 1=((J + 1)*(2*J + 7)*(2*J + 9)):=by norm_num [shapeNum,prod_range_succ]
  have O:olderNum (J+2*1) 3=(65*(2*(J+2) + 9)*(2*(J+2) + 11)*(3*(J+2)^12 + 216*(J+2)^11 + 7588*(J+2)^10 + 170160*(J+2)^9 + 2684554*(J+2)^8 + 31109088*(J+2)^7 + 269126524*(J+2)^6 + 1734315120*(J+2)^5 + 8159428493*(J+2)^4 + 26809891896*(J+2)^3 + 56781337088*(J+2)^2 + 67563769920*(J+2) + 33337839650)):=by
    simp only [olderNum,MellinOddRRAllOddFourthShellData.num10,show (2:ℚ)*1=2 by norm_num]
  have W:waveNum (J+2*1) 3 1=(-(J+2)*((J+2) + 12)*((J+2) + 13)*((J+2) - 1*1)*(26*(J+2)^2 + 312*(J+2) + 1835/2)):=by
    simp only [waveNum,w31Num,show (2:ℚ)*1=2 by norm_num]
  unfold rawNum17 num17 cancel17
  rw [S,O,W]
  exact polynomial17 J

#print axioms numFactor17
end
end AdS4CFT3.MellinOddRRAllOddSixthShellData
