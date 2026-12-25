import AdS4CFT3.MellinOddKKSecondRadialLowestWaveForms
/-!
# Actual lowest collinear wave, absolute radial shell 1
This bounded algebraic identity is one component of the original d=2 observation.
-/
namespace AdS4CFT3.MellinOddKKSecondRadialLowestWaveShell1
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKSecondRadialObservation (N R1 R2)
open MellinOddKKSecondRadialAngularForm (form closedCoeff)
open MellinOddKKDepthNormalizedColumn (observation)
open MellinOddKKDirichletNodeFunctional (B)
noncomputable section

open MellinOddKKSecondRadialLowestWaveForms (L0 L1 L2 lowest)
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

theorem shell1 {A:ℚ} (hA:1/2<A) {J:ℕ} (hJ:4≤J):
    N A J*R1 A J*form A J 1 0/poch (2*(A+J-2)) 4=L1 A J:=by
  have A0:0<A:=by linarith
  have J0:(4:ℚ)≤J:=by exact_mod_cast hJ
  unfold N R1 form L1
  norm_num [closedCoeff,B,poch,sum_range_succ,Nat.descFactorial_succ]
  field_simp (disch:=first | positivity | linarith) <;> ring

#print axioms shell1
end
end AdS4CFT3.MellinOddKKSecondRadialLowestWaveShell1
