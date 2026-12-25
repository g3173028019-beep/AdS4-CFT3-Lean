import AdS4CFT3.MellinOddKKSecondRadialObservation
/-!
# Three absolute lowest-wave shell contributions from d=2
Each term retains its actual radial normalization and marked angular moment.
-/
namespace AdS4CFT3.MellinOddKKSecondRadialLowestWaveForms
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKSecondRadialObservation (N R1 R2)
open MellinOddKKSecondRadialAngularForm (form closedCoeff)
open MellinOddKKDepthNormalizedColumn (observation)
open MellinOddKKDirichletNodeFunctional (B)
noncomputable section

def L0 (A J:ℚ):ℚ:=3*J*(J-3)*(J-2)*(J-1)/(8*A*(A+1)*(A+J-2)*(A+J-1))

def L1 (A J:ℚ):ℚ:=J*(2*A-1)*(J-3)*(J-2)*(J-1)*(2*A+2*J-1)/
    (4*A*(A+1)*(2*J-1)*(A+J-2)*(A+J-1))

def L2 (A J:ℚ):ℚ:=J*(2*A-1)*(2*A+1)*(J-3)*(J-2)*(J-1)*(2*A+2*J-3)*(2*A+2*J-1)/
    (8*A*(A+1)*(2*J-3)*(2*J-1)*(A+J-2)*(A+J-1))

def lowest (J:ℚ):ℚ:=2*J*(J-3)*(J-2)*(J-1)/((2*J-3)*(2*J-1))

end
end AdS4CFT3.MellinOddKKSecondRadialLowestWaveForms
