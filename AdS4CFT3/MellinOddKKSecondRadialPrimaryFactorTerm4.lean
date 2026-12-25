import AdS4CFT3.MellinOddKKSecondRadialPrimaryFactor
/-! Exact accounting of next-spin depth-two ancestor in the original second inward Ward equation. -/
namespace AdS4CFT3.MellinOddKKSecondRadialPrimaryFactorTerm4
open MellinOddKKSecondRadialPrimaryFactor
open MellinOddKKSecondRadialClosedSource (c0 c1 c2 poleOne poleTwo)
open MellinOddKKFirstRadialPublishedFactor (X Y shiftA shiftJ angularDifference)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
noncomputable section
def term (A J:ℚ):ℚ:=-shiftJ A J*middle A (J+2)

def num (A J:ℚ):ℚ:=(A+J)*(J+1)*(J+2)*(A+J+1)*(2*A+J+1)*(2*A+J+2)*(4*A^3+8*A^2*J+12*A^2+4*A*J^2+12*A*J+6*A+1)

def den (A J:ℚ):ℚ:=16*A*(2*J+3)*(2*A+2*J+1)^2*(2*A+2*J+3)*(2*A+2*J+5)*(4*A+2*J+3)

theorem exact {A J:ℚ} (hA:5/2<A) (hJ:0≤J):term A J=num A J/den A J:=by
  have A0:0<A:=by linarith
  unfold term num den shiftJ middle
  field_simp (disch:=first | positivity | linarith) <;> ring

#print axioms exact
end
end AdS4CFT3.MellinOddKKSecondRadialPrimaryFactorTerm4
