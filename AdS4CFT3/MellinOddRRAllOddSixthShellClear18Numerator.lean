import AdS4CFT3.MellinOddRRAllOddSixthShellClear18Polynomial
import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddRRAllOddSixthShellData
/-! Exact original s17 RR optical residual contribution 18. -/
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

theorem numFactor18 (J:ℚ):rawNum18 J=num18 J*cancel18 J:=by
  have S:shapeNum J 2=((J + 1)*(2*J + 7)*(2*J + 9)*(J + 3)*(2*J + 11)*(2*J + 13)):=by norm_num [shapeNum,prod_range_succ] <;> ring
  have O:olderNum (J+2*2) 3=(65*(2*(J+4) + 9)*(2*(J+4) + 11)*(3*(J+4)^12 + 216*(J+4)^11 + 7588*(J+4)^10 + 170160*(J+4)^9 + 2684554*(J+4)^8 + 31109088*(J+4)^7 + 269126524*(J+4)^6 + 1734315120*(J+4)^5 + 8159428493*(J+4)^4 + 26809891896*(J+4)^3 + 56781337088*(J+4)^2 + 67563769920*(J+4) + 33337839650)):=by
    simp only [olderNum,MellinOddRRAllOddFourthShellData.num10,show (2:ℚ)*2=4 by norm_num]
  have W:waveNum (J+2*2) 3 2=(2*(J+4)*((J+4) - 1*1)*((J+4) - 1*2)*((J+4) - 1*3)):=by
    simp only [waveNum,w32Num,show (2:ℚ)*2=4 by norm_num]
  unfold rawNum18 num18 cancel18
  rw [S,O,W]
  exact polynomial18 J

#print axioms numFactor18
end
end AdS4CFT3.MellinOddRRAllOddSixthShellData
