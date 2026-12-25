import AdS4CFT3.MellinOddKKSecondRadialLowestWave
/-!
# Second-depth middle-wave normalization from the two contributing radial shells

At spin J−2 the r=2 shell has only the lowest J−4 contribution.
The r=0 and r=1 shell observations at displacements zero and two
suffice for the actual middle even coefficient. Their exact
rational differences are proved separately, using the original
absolute N and relative R factors.
-/
namespace AdS4CFT3.MellinOddKKSecondRadialMiddleWaveForms
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKSecondRadialObservation (N R1 R2)
open MellinOddKKSecondRadialAngularForm (form closedCoeff)
open MellinOddKKSecondRadialLowestWaveForms (L0 L1 L2)
noncomputable section

def stepTwo (A J:ℚ):ℚ:=
  (A+J-2)*(A+J-1)^2/(4*(2*A+2*J-3))

def M0 (A J:ℚ):ℚ:=
  -J*(A+J)*(2*A+J)*(J-1)*(2*A+J-1)/
    (4*A*(2*A+2*J-3)*(2*A+2*J+1)*(4*A+2*J-1))

def M1 (A J:ℚ):ℚ:=
  -J*(2*A-1)*(2*A+J)*(J-1)*(A+J-1)*(2*A+J-1)/
    (4*A*(2*J-1)*(2*A+2*J-3)*(4*A+2*J-1))

def middle (A J:ℚ):ℚ:=
  -J*(2*A+J)*(J-1)*(2*A+J-1)*(4*A^3+8*A^2*J-4*A^2+4*A*J^2-4*A*J-2*A+1)/
    (4*A*(2*J-1)*(2*A+2*J-3)*(2*A+2*J+1)*(4*A+2*J-1))

theorem summed {A J:ℚ} (hA:1/2<A) (hJ:4≤J):M0 A J+M1 A J=middle A J:=by
  have A0:0<A:=by linarith
  unfold M0 M1 middle
  field_simp (disch:=first | positivity | linarith) <;> ring

#print axioms summed
end
end AdS4CFT3.MellinOddKKSecondRadialMiddleWaveForms
