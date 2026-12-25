import AdS4CFT3.MellinOddKKSecondRadialMiddleWaveShell0
import AdS4CFT3.MellinOddKKSecondRadialMiddleWaveShell1
import AdS4CFT3.MellinOddKKSecondRadialMiddleWaveShell2
/-!
# Actual middle normalized second-depth even wave

Join the three separately proved original shell contributions,
subtracting the lowest-wave observation. This is a direct
physical two-step collinear readout, not a fitted spectrum.
-/
namespace AdS4CFT3.MellinOddKKSecondRadialMiddleWave
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKSecondRadialObservation (N R1 R2)
open MellinOddKKSecondRadialAngularForm (form)
open MellinOddKKDepthNormalizedColumn (observation)
open MellinOddKKSecondRadialLowestWaveForms (L0 L1 L2 lowest)
open MellinOddKKSecondRadialMiddleWaveForms (stepTwo M0 M1 middle summed)
noncomputable section

theorem actual {A:ℚ} (hA:1/2<A) (u:ℕ) (hu:2≤u):
    stepTwo A (2*u:ℕ)*(observation A (2*u) 2 2-observation A (2*u) 2 0)=
      middle A (2*u:ℕ):=by
  rw [MellinOddKKSecondRadialObservation.actual hA u 2 hu,
    MellinOddKKSecondRadialLowestWave.actual hA u hu]
  let J:=2*u
  have J0:4≤J:=by unfold J;omega
  rw [←MellinOddKKSecondRadialLowestWave.total hA (by exact_mod_cast J0)]
  change stepTwo A J*(N A J*(form A J 0 2+R1 A J*form A J 1 2+R2 A J*form A J 2 2)/
      poch (2*(A+J-2)+2) 4-(L0 A J+L1 A J+L2 A J))=middle A J
  calc
    _=stepTwo A J*(N A J*form A J 0 2/poch (2*(A+J-2)+2) 4-L0 A J)+
      stepTwo A J*(N A J*R1 A J*form A J 1 2/poch (2*(A+J-2)+2) 4-L1 A J)+
      stepTwo A J*(N A J*R2 A J*form A J 2 2/poch (2*(A+J-2)+2) 4-L2 A J):=by ring
    _=_:=by
      rw [MellinOddKKSecondRadialMiddleWaveShell0.measured hA J0,MellinOddKKSecondRadialMiddleWaveShell1.measured hA J0,MellinOddKKSecondRadialMiddleWaveShell2.measured hA J0,sub_self,mul_zero,add_zero,summed hA (by exact_mod_cast J0)]

#print axioms actual
end
end AdS4CFT3.MellinOddKKSecondRadialMiddleWave
