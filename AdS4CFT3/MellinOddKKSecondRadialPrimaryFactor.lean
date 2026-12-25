import AdS4CFT3.MellinOddKKFirstRadialPublishedFactor
import AdS4CFT3.MellinOddKKSecondRadialClosedSource
import AdS4CFT3.MellinOddKKSecondRadialClippedHighest
import AdS4CFT3.MellinOddKKSecondRadialMiddleWaveForms
/-!
# Algebraic second inward Ward primary factor at arbitrary spin

The five actual descendants have three weights at depth two and
two weights at depth one. The first inward ancestor already has
its independent closed all-spin residue. Factor out the same
leading angular source and leave the original final Ward head
outside. This module states each contribution explicitly.
-/
namespace AdS4CFT3.MellinOddKKSecondRadialPrimaryFactor
open MellinOddKKSecondRadialClosedSource (c0 c1 c2 poleOne poleTwo reducedTwo)
open MellinOddKKFirstRadialPublishedFactor (X Y shiftA shiftJ ward published angularDifference)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
noncomputable section

def rate (A J:ℚ):ℚ:=shiftA A J*shiftA (A+1) J

def spinFour (A J:ℚ):ℚ:=shiftJ A J*shiftJ A (J+2)

def rawSecond (A J:ℚ):ℚ:=rate A J*reducedTwo A J

def subLeading (A J:ℚ):ℚ:=highest A J+shiftJ A J*middle A (J+2)+spinFour A J*lowest (J+4)

def subFirst (A J:ℚ):ℚ:=angularDifference A J*X (A+1) J+
  shiftJ A J*angularDifference A (J+2)*Y (J+2)

def residue (A J:ℚ):ℚ:=rawSecond A J-subLeading A J-subFirst A J

def poly (A J:ℚ):ℚ:=
  8*A^3*J^2+32*A^3*J+30*A^3+8*A^2*J^3+36*A^2*J^2+44*A^2*J+10*A^2+
  2*A*J^4+8*A*J^3+4*A*J^2-14*A*J-12*A-J^4-6*J^3-13*J^2-12*J-4

def simplified (A J:ℚ):ℚ:=(A-1)*(A+J)*(2*A-1)*(2*A+1)*(A+J+1)*poly A J/
 (16*A*(A+1)*(2*J+3)*(2*J+5)*(2*A+2*J+1)*(2*A+2*J+3)*(4*A+2*J+1)*(4*A+2*J+3))

/-- All nonzero first-inward denominators are known positive at p>1. -/
theorem firstRate {p J:ℚ} (hp:1<p) (hJ:0≤J):
    published J p*ward (p+2) J/(16*ward p J)=angularDifference ((p+4)/2) J:=by
  have H:=MellinOddKKFirstRadialPublishedFactor.reduced hp hJ
  unfold MellinOddKKFirstRadialPublishedFactor.primaryRatio at H
  dsimp only at H
  rw [MellinOddKKFirstRadialPublishedFactor.angular_reduced (by linarith) hJ] at H
  rw [←H]
  have w0:0<ward p J:=by unfold ward; positivity [sub_pos.mpr hp]
  have w1:0<ward (p+2) J:=by unfold ward; positivity [show 0<p+2-1 by linarith]
  field_simp [w0.ne',w1.ne'] <;> ring

end
end AdS4CFT3.MellinOddKKSecondRadialPrimaryFactor
