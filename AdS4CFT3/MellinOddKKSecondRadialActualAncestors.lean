import AdS4CFT3.MellinOddKKSecondRadialHeadRatioCore
import AdS4CFT3.MellinOddKKSecondRadialPrimaryFactor
import AdS4CFT3.MellinOddKKSecondRadialClippedMiddle
import AdS4CFT3.MellinOddKKSecondRadialActualMiddle
import AdS4CFT3.MellinOddKKSecondRadialActualLowest
import AdS4CFT3.MellinOddKKAllSpinFirstInward
/-!
# Five physical ancestor transfers in the actual q=2 primary equation

The old finite-band candidate is not used. Each term uses its
currently proved genuine Mack/Barnes physical descendant and an
already independently proved lower radial spectrum. In particular
all J=0 and J=2 clipped endpoints retain their actual support.
-/
namespace AdS4CFT3.MellinOddKKSecondRadialActualAncestors
open Finset
open MellinOddKKChargeReadout (a₀ spectrum head₀)
open MellinOddKKProjectedRadialRecursion (entry)
open MellinOddKKClosedProjectedRecurrence (exactSource)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKFirstRadialPublishedFactor (X Y shiftA shiftJ ward published angularDifference)
open MellinOddKKFirstRadialWeightShifts (leading radial_weight spin_weight)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
open MellinOddKKSecondRadialPrimaryFactor (rate spinFour rawSecond subLeading subFirst residue)
open MellinOddKKRationalPhysicalProjection (transfer)
noncomputable section

theorem leadingHead (p j:ℕ) (hp:1<(p:ℚ)):
    spectrum p 0 j*head₀ p 0 (2*j)=weight (a₀ p) (2*j):=by
  rw [leading p j hp]
  have H:head₀ p 0 (2*j)≠0:=(MellinOddKKFiniteWardWindow.head_pos hp 0 (2*j)).ne'
  field_simp [H]

theorem firstHead (p j:ℕ) (hp:1<(p:ℚ)):
    spectrum p 1 j*head₀ p 1 (2*j)=weight (a₀ p) (2*j)*angularDifference (a₀ p) (2*j:ℕ):=by
  rw [MellinOddKKAllSpinFirstInward.actual p j hp,leading p j hp]
  calc
    _=weight (a₀ p) (2*j)*(published (2*j:ℕ) p*(head₀ p 1 (2*j)/head₀ p 0 (2*j))):=by ring
    _=_:=by
      rw [MellinOddKKSecondRadialPrimaryHead.ratio01 hp,
        ←mul_div_assoc,MellinOddKKSecondRadialPrimaryFactor.firstRate hp (Nat.cast_nonneg (α:=ℚ) (2*j))]
      rfl

theorem source (p l:ℕ) (hp:1<(p:ℚ)):
    exactSource p 2 l=weight (a₀ p) (2*l)*rawSecond (a₀ p) (2*l:ℕ):=by
  have A0:0<a₀ (p:ℚ):=by unfold a₀;linarith
  rw [MellinOddKKSecondRadialClosedSource.actual hp]
  rw [show a₀ (p:ℚ)+2=(a₀ p+1)+1 by ring,radial_weight (by positivity),radial_weight A0]
  unfold rawSecond rate
  ring

theorem leadSame (p l:ℕ) (hp:1<(p:ℚ)):
    entry p 2 l 0 l=weight (a₀ p) (2*l)*highest (a₀ p) (2*l:ℕ):=by
  unfold entry
  rw [Nat.sub_zero,MellinOddKKSecondRadialClippedHighest.actual p 0 l hp]
  simp only [Nat.cast_zero,add_zero,←mul_assoc,leadingHead p l hp]

theorem leadNext (p l:ℕ) (hp:1<(p:ℚ)):
    entry p 2 l 0 (l+1)=weight (a₀ p) (2*(l+1))*middle (a₀ p) (2*(l+1):ℕ):=by
  have T:transfer p 0 (2*(l+1)) 2 (2*l)=head₀ p 0 (2*(l+1))*middle (a₀ p) (2*(l+1):ℕ):=by
    cases l with
    | zero=>simpa using MellinOddKKSecondRadialClippedMiddle.actual p 0 hp
    | succ l=>simpa only [Nat.add_sub_cancel,Nat.cast_zero,add_zero] using
        MellinOddKKSecondRadialActualMiddle.actual p 0 (l+1+1) hp (by omega)
  unfold entry
  rw [Nat.sub_zero,T,←mul_assoc,leadingHead p (l+1) hp]

theorem leadThird (p l:ℕ) (hp:1<(p:ℚ)):
    entry p 2 l 0 (l+2)=weight (a₀ p) (2*(l+2))*lowest (2*(l+2):ℕ):=by
  unfold entry
  rw [Nat.sub_zero]
  have T:=MellinOddKKSecondRadialActualLowest.actual p 0 (l+2) hp (by omega)
  rw [Nat.add_sub_cancel] at T
  rw [T,←mul_assoc,leadingHead p (l+2) hp]

theorem firstSame (p l:ℕ) (hp:1<(p:ℚ)):
    entry p 2 l 1 l=weight (a₀ p) (2*l)*angularDifference (a₀ p) (2*l:ℕ)*X (a₀ p+1) (2*l:ℕ):=by
  have T:transfer p 1 (2*l) 1 (2*l)=head₀ p 1 (2*l)*X (a₀ p+1) (2*l:ℕ):=by
    cases l with
    | zero=>simpa using MellinOddKKFirstRadialScalarTransfer.actual p 1 hp
    | succ l=>simpa only [Nat.cast_one] using MellinOddKKFirstRadialActualWaves.upper p 1 l hp
  unfold entry
  rw [show 2-1=1 by decide,T,←mul_assoc,firstHead p l hp]

theorem firstNext (p l:ℕ) (hp:1<(p:ℚ)):
    entry p 2 l 1 (l+1)=weight (a₀ p) (2*(l+1))*angularDifference (a₀ p) (2*(l+1):ℕ)*Y (2*(l+1):ℕ):=by
  unfold entry
  rw [show 2-1=1 by decide,MellinOddKKFirstRadialActualWaves.lower p 1 l hp,←mul_assoc,firstHead p (l+1) hp]

theorem actualResidual (p l:ℕ) (hp:1<(p:ℚ)):
    spectrum p 2 l=weight (a₀ p) (2*l)*residue (a₀ p) (2*l:ℕ)/head₀ p 2 (2*l):=by
  let A:=a₀ (p:ℚ)
  let J:=2*l
  have A0:0<A:=by unfold A a₀;linarith
  rw [MellinOddKKClosedProjectedRecurrence.physical p 2 l hp]
  norm_num only [show (2:ℕ)+1=3 by decide,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.sub_zero,
    show 2-1=1 by decide,show (1:ℕ)+1=2 by decide,Nat.add_zero]
  rw [source p l hp,leadSame p l hp,leadNext p l hp,leadThird p l hp,firstSame p l hp,firstNext p l hp]
  rw [show 2*(l+1)=J+2 by unfold J;omega,show 2*(l+2)=(J+2)+2 by unfold J;omega,
    spin_weight A0 (J+2),spin_weight A0 J]
  unfold residue subLeading subFirst spinFour
  dsimp only [A,J]
  push_cast
  ring

#print axioms actualResidual
end
end AdS4CFT3.MellinOddKKSecondRadialActualAncestors
