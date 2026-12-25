import AdS4CFT3.MellinOddKKSecondRadialMiddleWaveForms
/-!
# Original second-depth middle-wave radial shell 2

This bounded rational identity uses the actual quartic marked
angular form, including every radial and beta factor. The
lowest wave has already been independently certified.
-/
namespace AdS4CFT3.MellinOddKKSecondRadialMiddleWaveShell2
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKSecondRadialObservation (N R1 R2)
open MellinOddKKSecondRadialAngularForm (form closedCoeff)
open MellinOddKKSecondRadialLowestWaveForms (L0 L1 L2)
open MellinOddKKDirichletNodeFunctional (B)
open MellinOddKKSecondRadialMiddleWaveForms (stepTwo M0 M1 middle)
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

theorem measured {A:ℚ} (hA:1/2<A) {J:ℕ} (hJ:4≤J):
    N A J*R2 A J*form A J 2 2/poch (2*(A+J-2)+2) 4=L2 A J:=by
  have A0:0<A:=by linarith
  have J0:(4:ℚ)≤J:=by exact_mod_cast hJ
  unfold N R2 form L2
  norm_num [closedCoeff,B,poch,sum_range_succ,Nat.descFactorial_succ]
  field_simp (disch:=first | positivity | linarith) <;> ring

#print axioms measured
end
end AdS4CFT3.MellinOddKKSecondRadialMiddleWaveShell2
