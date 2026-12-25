import AdS4CFT3.MellinOddKKFirstRadialActualWaves
import AdS4CFT3.MellinOddKKFirstRadialScalarTransfer
import AdS4CFT3.MellinOddKKFirstRadialWeightShifts
/-!
# All-spin first inward odd-KK spectrum from the original Ward source

The exact physical source, two absolute d=1 descendant weights,
and original primary head are now the inputs to a two-ancestor
radial equation. The theorem identifies the complete all-spin
q=1 physical spectrum with the rational same-spin transfer
independently extracted from the published tree ancillary.
The zero-spin endpoint is separately treated by the original
one-shell scalar block. No finite-spin interpolation occurs.
-/
namespace AdS4CFT3.MellinOddKKAllSpinFirstInward
open MellinOddKKChargeReadout (a₀ B₀ spectrum head₀)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKFirstRadialPublishedFactor (X Y shiftA shiftJ bare ward primaryRatio published)
open MellinOddKKFirstRadialWeightShifts (leading radial_weight spin_weight head_ratio)
open MellinOddKKProjectedRadialRecursion (entry)
open MellinOddKKClosedProjectedRecurrence (exactSource)
open MellinOddKKRationalPhysicalProjection (transfer)
noncomputable section

theorem upper (p l:ℕ) (hp:1<(p:ℚ)):
    transfer p 0 (2*l) 1 (2*l)=head₀ p 0 (2*l)*X (a₀ p) (2*l:ℕ):=by
  cases l with
  | zero=>simpa only [Nat.mul_zero,Nat.cast_zero,add_zero] using MellinOddKKFirstRadialScalarTransfer.actual p 0 hp
  | succ l=>simpa only [Nat.cast_zero,add_zero] using MellinOddKKFirstRadialActualWaves.upper p 0 l hp

theorem entry_same (p l:ℕ) (hp:1<(p:ℚ)):
    entry p 1 l 0 l=weight (a₀ p) (2*l)*X (a₀ p) (2*l:ℕ):=by
  unfold entry
  rw [Nat.sub_zero,leading p l hp,upper p l hp]
  have H:head₀ p 0 (2*l)≠0:=(MellinOddKKFiniteWardWindow.head_pos hp 0 (2*l)).ne'
  field_simp [H] <;> ring

theorem entry_higher (p l:ℕ) (hp:1<(p:ℚ)):
    entry p 1 l 0 (l+1)=weight (a₀ p) (2*(l+1))*Y (2*(l+1):ℕ):=by
  unfold entry
  rw [Nat.sub_zero,leading p (l+1) hp,MellinOddKKFirstRadialActualWaves.lower p 0 l hp]
  have H:head₀ p 0 (2*(l+1))≠0:=(MellinOddKKFiniteWardWindow.head_pos hp 0 (2*(l+1))).ne'
  field_simp [H] <;> ring

theorem source (p l:ℕ) (hp:1<(p:ℚ)):
    exactSource p 1 l=weight (a₀ p) (2*l)*shiftA (a₀ p) (2*l:ℕ)*bare (a₀ p) (2*l:ℕ):=by
  have A0:0<a₀ (p:ℚ):=by unfold a₀;linarith
  rw [MellinOddKKFirstRadialClosedSource.first hp,radial_weight A0]
  have B:B₀ (p:ℚ)=a₀ p-1/2:=by unfold B₀ a₀;ring
  rw [B]
  unfold bare
  push_cast
  rw [show a₀ (p:ℚ)-1/2+2*l+2=a₀ p+3/2+2*l by ring]
  rw [show a₀ (p:ℚ)-1/2+1=a₀ p+1/2 by ring]

theorem actual (p l:ℕ) (hp:1<(p:ℚ)):
    spectrum p 1 l=spectrum p 0 l*published (2*l:ℕ) p:=by
  let J:=2*l;let A:=a₀ (p:ℚ)
  have A0:0<A:=by unfold A a₀;linarith
  have J0:0<(J:ℚ)+1:=by positivity
  have H0:head₀ p 0 J≠0:=(MellinOddKKFiniteWardWindow.head_pos hp 0 J).ne'
  have H1:head₀ p 1 J≠0:=(MellinOddKKFiniteWardWindow.head_pos hp 1 J).ne'
  rw [←MellinOddKKFirstRadialPublishedFactor.reduced hp (Nat.cast_nonneg (α:=ℚ) J)]
  rw [MellinOddKKClosedProjectedRecurrence.first_inward p l hp,source p l hp,
     entry_same p l hp,entry_higher p l hp,leading p l hp]
  rw [show 2*(l+1)=J+2 by unfold J;omega,spin_weight A0]
  change (weight A J*shiftA A J*bare A J-weight A J*X A J-
      weight A J*shiftJ A J*Y (J+2:ℕ))/head₀ p 1 J=
    weight A J/head₀ p 0 J*primaryRatio p J
  unfold primaryRatio
  change _=weight A J/head₀ p 0 J*
    ((shiftA A J*bare A J-X A J-shiftJ A J*Y (J+2))*16*ward p J/ward ((p:ℚ)+2) J)
  push_cast
  have W:=head_ratio hp J
  rw [show (shiftA A J*bare A J-X A J-shiftJ A J*Y (J+2))*16*ward p J/ward ((p:ℚ)+2) J=
    (shiftA A J*bare A J-X A J-shiftJ A J*Y (J+2))*
      (16*ward p J/ward ((p:ℚ)+2) J) by ring,←W]
  field_simp [H0,H1] <;> ring

#print axioms actual
end
end AdS4CFT3.MellinOddKKAllSpinFirstInward
