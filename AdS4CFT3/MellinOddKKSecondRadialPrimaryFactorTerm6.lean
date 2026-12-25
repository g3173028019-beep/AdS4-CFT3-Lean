import AdS4CFT3.MellinOddKKSecondRadialPrimaryFactor
/-! Exact accounting of same-spin first-inward ancestor in the original second inward Ward equation. -/
namespace AdS4CFT3.MellinOddKKSecondRadialPrimaryFactorTerm6
open MellinOddKKSecondRadialPrimaryFactor
open MellinOddKKSecondRadialClosedSource (c0 c1 c2 poleOne poleTwo)
open MellinOddKKFirstRadialPublishedFactor (X Y shiftA shiftJ angularDifference)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
noncomputable section
def term (A J:ℚ):ℚ:=-angularDifference A J*X (A+1) J

def num (A J:ℚ):ℚ:=-(A-1)*(A+J)*(2*A-1)*(A+J+1)^2*(2*A+J+1)*(2*A+J+2)*(2*A*J+3*A+J^2+J-1)

def den (A J:ℚ):ℚ:=4*A*(2*J+3)*(2*A+2*J+1)^2*(2*A+2*J+3)*(4*A+2*J-1)*(4*A+2*J+3)

theorem exact {A J:ℚ} (hA:5/2<A) (hJ:0≤J):term A J=num A J/den A J:=by
  have A0:0<A:=by linarith
  unfold term num den angularDifference X
  field_simp (disch:=first | positivity | linarith) <;> ring

#print axioms exact
end
end AdS4CFT3.MellinOddKKSecondRadialPrimaryFactorTerm6
