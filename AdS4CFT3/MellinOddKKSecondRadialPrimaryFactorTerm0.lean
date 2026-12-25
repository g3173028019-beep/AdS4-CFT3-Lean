import AdS4CFT3.MellinOddKKSecondRadialPrimaryFactor
/-! Exact accounting of bare pole 0 in the original second inward Ward equation. -/
namespace AdS4CFT3.MellinOddKKSecondRadialPrimaryFactorTerm0
open MellinOddKKSecondRadialPrimaryFactor
open MellinOddKKSecondRadialClosedSource (c0 c1 c2 poleOne poleTwo)
open MellinOddKKFirstRadialPublishedFactor (X Y shiftA shiftJ angularDifference)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
noncomputable section
def term (A J:ℚ):ℚ:=rate A J*c0 A*poleTwo (A+3/2) J

def num (A J:ℚ):ℚ:=9*(A+J)*(2*A-1)*(2*A+1)*(2*A+3)*(2*A+5)*(A+J+1)

def den (A J:ℚ):ℚ:=128*A*(A+1)*(2*A+2*J-1)*(2*A+2*J+1)^2*(2*A+2*J+3)*(2*A+2*J+5)*(2*A+2*J+7)

theorem exact {A J:ℚ} (hA:5/2<A) (hJ:0≤J):term A J=num A J/den A J:=by
  have A0:0<A:=by linarith
  unfold term num den rate c0 poleTwo shiftA
  field_simp (disch:=first | positivity | linarith) <;> ring

#print axioms exact
end
end AdS4CFT3.MellinOddKKSecondRadialPrimaryFactorTerm0
