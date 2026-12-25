import AdS4CFT3.MellinOddKKSecondRadialLowestWaveShell0
import AdS4CFT3.MellinOddKKSecondRadialLowestWaveShell1
import AdS4CFT3.MellinOddKKSecondRadialLowestWaveShell2
/-!
# The actual second-depth lowest even collinear wave
Join the three independent absolute radial shell proofs, without replaying their algebra.
-/
namespace AdS4CFT3.MellinOddKKSecondRadialLowestWave
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKSecondRadialObservation (N R1 R2)
open MellinOddKKSecondRadialAngularForm (form closedCoeff)
open MellinOddKKDepthNormalizedColumn (observation)
open MellinOddKKDirichletNodeFunctional (B)
noncomputable section

open MellinOddKKSecondRadialLowestWaveForms (L0 L1 L2 lowest)
theorem total {A J:ℚ} (hA:1/2<A) (hJ:4≤J):L0 A J+L1 A J+L2 A J=lowest J:=by
  have A0:0<A:=by linarith
  unfold L0 L1 L2 lowest
  field_simp (disch:=first | positivity | linarith) <;> ring

theorem actual {A:ℚ} (hA:1/2<A) (u:ℕ) (hu:2≤u):
    observation A (2*u) 2 0=lowest (2*u:ℕ):=by
  rw [MellinOddKKSecondRadialObservation.actual hA u 0 hu]
  let J:=2*u
  have J0:4≤J:=by unfold J;omega
  change N A J*(form A J 0 0+R1 A J*form A J 1 0+R2 A J*form A J 2 0)/
    poch (2*(A+J-2)+0) 4=_
  rw [add_zero]
  calc
    _=N A J*form A J 0 0/poch (2*(A+J-2)) 4+
      N A J*R1 A J*form A J 1 0/poch (2*(A+J-2)) 4+
      N A J*R2 A J*form A J 2 0/poch (2*(A+J-2)) 4:=by ring
    _=_:=by
      rw [MellinOddKKSecondRadialLowestWaveShell0.shell0 hA J0,MellinOddKKSecondRadialLowestWaveShell1.shell1 hA J0,MellinOddKKSecondRadialLowestWaveShell2.shell2 hA J0,total hA (by exact_mod_cast J0)]

#print axioms actual
end
end AdS4CFT3.MellinOddKKSecondRadialLowestWave
