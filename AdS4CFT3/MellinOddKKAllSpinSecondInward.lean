import AdS4CFT3.MellinOddKKSecondRadialPrimaryHead
import AdS4CFT3.MellinOddKKSecondRadialActualAncestors
/-!
# The complete all-spin second inward physical OPE spectrum

An independent general Ward-source theorem, rather than a
finite-band extrapolation: the exact zero, two leading radial
and first radial ancestor equations have all been discharged.
At every physical integer charge p>1 and arbitrary even J, the
actual q=2 coefficient divided by the leading one is the
explicit rational cubic first inferred from small spin.
-/
namespace AdS4CFT3.MellinOddKKAllSpinSecondInward
open MellinOddKKChargeReadout (a₀ spectrum head₀)
open MellinOddKKSecondRadialPrimaryHead (primaryGain ratio02)
open MellinOddKKSecondRadialPrimaryFactor (simplified)
open MellinOddKKFirstRadialWeightShifts (leading)
open MellinOddKKCollinearDirectIncoming (weight)
noncomputable section

theorem actual (p l:ℕ) (hp:1<(p:ℚ)):
    spectrum p 2 l=spectrum p 0 l*primaryGain (2*l:ℕ) p:=by
  let A:=a₀ (p:ℚ)
  let J:=2*l
  have A0:5/2<A:=by unfold A a₀;linarith
  have J0:0≤(J:ℚ):=by positivity
  have H0:head₀ p 0 J≠0:=(MellinOddKKFiniteWardWindow.head_pos hp 0 J).ne'
  have H2:head₀ p 2 J≠0:=(MellinOddKKFiniteWardWindow.head_pos hp 2 J).ne'
  rw [MellinOddKKSecondRadialActualAncestors.actualResidual p l hp,
    MellinOddKKSecondRadialPrimaryFactorCombine.reduced A0 J0,leading p l hp]
  rw [←MellinOddKKSecondRadialPrimaryHead.closed hp J0]
  change weight A J*simplified A J/head₀ p 2 J=weight A J/head₀ p 0 J*
    (simplified A J*256*MellinOddKKFirstRadialPublishedFactor.ward p J/
      MellinOddKKFirstRadialPublishedFactor.ward ((p:ℚ)+4) J)
  rw [show simplified A J*256*MellinOddKKFirstRadialPublishedFactor.ward p J/
      MellinOddKKFirstRadialPublishedFactor.ward ((p:ℚ)+4) J=simplified A J*
        (256*MellinOddKKFirstRadialPublishedFactor.ward p J/
          MellinOddKKFirstRadialPublishedFactor.ward ((p:ℚ)+4) J) by ring,
      ←ratio02 hp J]
  field_simp [H0,H2] <;> ring

#print axioms actual
end
end AdS4CFT3.MellinOddKKAllSpinSecondInward
