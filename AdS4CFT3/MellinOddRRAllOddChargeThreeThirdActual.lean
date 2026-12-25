import AdS4CFT3.MellinOddRRAllOddChargeThreeThirdResidue
import AdS4CFT3.MellinOddRRAllOddChargeThreeSecondTree
import AdS4CFT3.MellinOddKKThirdRadialRelativeClosed
/-!
# Original absolute p=3 third-inward tree coefficient

Use the original physical projected recurrence directly, rather
than a pending normalized q=3 combined polynomial. The source is
the actual four-pole bare tree row; all nine ancestor transfers
are the true relative Ward readouts. The lower two independently
measured primaries are already exact.
-/
namespace AdS4CFT3.MellinOddRRAllOddChargeThreeThirdActual
open Finset
open MellinOddKKChargeReadout (a₀ spectrum head₀)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKProjectedRadialRecursion (entry)
open MellinOddKKClosedProjectedRecurrence (exactSource)
open MellinOddKKRelativePhysicalTransfer (relative factored)
open MellinOddKKFirstRadialWeightShifts (radial_weight spin_weight)
open MellinOddKKFirstRadialPublishedFactor (X Y shiftA shiftJ angularDifference)
open MellinOddKKSecondRadialPrimaryFactor (simplified spinFour)
open MellinOddKKThirdRadialPrimaryFactor (X3 W3 source subLeading subFirst subSecond residue closed rate spinSix)
open MellinOddKKThirdRadialIntermediateShellForms (wave1 wave2)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
open MellinOddKKThirdRadialRelativeClosed
noncomputable section

theorem source3 (l:ℕ):exactSource 3 3 l=weight (7/2) (2*l)*source (7/2) (2*l:ℕ):=by
  rw [MellinOddKKThirdRadialClosedSource.actual (by norm_num:1<(3:ℚ))]
  norm_num only [a₀,show ((3:ℚ)+4)/2=7/2 by norm_num]
  rw [show (13/2:ℚ)=((7/2+1)+1)+1 by ring,
    radial_weight (by norm_num:0<((7/2:ℚ)+1)+1),radial_weight (by norm_num:0<(7/2:ℚ)+1),
    radial_weight (by norm_num:0<(7/2:ℚ))]
  unfold source rate
  ring

theorem head0 (j:ℕ):spectrum 3 0 j*head₀ 3 0 (2*j)=weight (7/2) (2*j):=by
  have H:=MellinOddKKSecondRadialActualAncestors.leadingHead 3 j (by norm_num)
  norm_num [a₀] at H
  exact H

theorem head1 (j:ℕ):spectrum 3 1 j*head₀ 3 1 (2*j)=weight (7/2) (2*j)*angularDifference (7/2) (2*j:ℕ):=by
  have H:=MellinOddKKSecondRadialActualAncestors.firstHead 3 j (by norm_num)
  norm_num [a₀] at H
  push_cast
  exact H

theorem head2 (j:ℕ):spectrum 3 2 j*head₀ 3 2 (2*j)=weight (7/2) (2*j)*simplified (7/2) (2*j:ℕ):=by
  have H:=MellinOddKKSecondRadialActualAncestors.actualResidual 3 j (by norm_num)
  norm_num only [Nat.cast_ofNat,a₀,show ((3:ℚ)+4)/2=7/2 by norm_num] at H
  rw [H,
    MellinOddRRAllOddChargeThreeSecondResidue.exact (by positivity:0≤((2*j:ℕ):ℚ))]
  exact div_mul_cancel₀ _ (MellinOddKKFiniteWardWindow.head_pos (by norm_num:1<(3:ℚ)) 2 (2*j)).ne'

theorem viaRelative (i j l:ℕ):entry 3 3 l i j=(spectrum 3 i j*head₀ 3 i (2*j))*relative 3 i j (3-i) l:=by
  unfold entry
  rw [←factored 3 i j (3-i) l (by norm_num)]
  ring

theorem entry00 (l:ℕ):entry 3 3 l 0 l=
    weight (7/2) (2*l)*X3 (7/2) (2*l:ℕ):=by
  rw [viaRelative,head0,show 3-0=(3:ℕ) by decide,same3 3 0 l (by norm_num)]
  all_goals norm_num [a₀]

theorem entry01 (l:ℕ):entry 3 3 l 0 (l+1)=
    weight (7/2) (2*(l+1))*wave1 (7/2) (2*(l+1):ℕ):=by
  rw [viaRelative,head0,show 3-0=(3:ℕ) by decide,next3 3 0 l (by norm_num)]
  all_goals norm_num [a₀]

theorem entry02 (l:ℕ):entry 3 3 l 0 (l+2)=
    weight (7/2) (2*(l+2))*wave2 (7/2) (2*(l+2):ℕ):=by
  rw [viaRelative,head0,show 3-0=(3:ℕ) by decide,third3 3 0 l (by norm_num)]
  all_goals norm_num [a₀]

theorem entry03 (l:ℕ):entry 3 3 l 0 (l+3)=
    weight (7/2) (2*(l+3))*W3 (2*(l+3):ℕ):=by
  rw [viaRelative,head0,show 3-0=(3:ℕ) by decide,fourth3 3 0 l (by norm_num)]
  all_goals norm_num [a₀]

theorem entry10 (l:ℕ):entry 3 3 l 1 l=
    weight (7/2) (2*l)*angularDifference (7/2) (2*l:ℕ)*highest (9/2) (2*l:ℕ):=by
  rw [viaRelative,head1,show 3-1=(2:ℕ) by decide,same2 3 1 l (by norm_num)]
  all_goals norm_num [a₀]

theorem entry11 (l:ℕ):entry 3 3 l 1 (l+1)=
    weight (7/2) (2*(l+1))*angularDifference (7/2) (2*(l+1):ℕ)*middle (9/2) (2*(l+1):ℕ):=by
  rw [viaRelative,head1,show 3-1=(2:ℕ) by decide,next2 3 1 l]
  all_goals norm_num [a₀]

theorem entry12 (l:ℕ):entry 3 3 l 1 (l+2)=
    weight (7/2) (2*(l+2))*angularDifference (7/2) (2*(l+2):ℕ)*lowest (2*(l+2):ℕ):=by
  rw [viaRelative,head1,show 3-1=(2:ℕ) by decide,third2 3 1 l]
  all_goals norm_num [a₀]

theorem entry20 (l:ℕ):entry 3 3 l 2 l=
    weight (7/2) (2*l)*simplified (7/2) (2*l:ℕ)*X (11/2) (2*l:ℕ):=by
  rw [viaRelative,head2,show 3-2=(1:ℕ) by decide,same1 3 2 l (by norm_num)]
  all_goals norm_num [a₀]

theorem entry21 (l:ℕ):entry 3 3 l 2 (l+1)=
    weight (7/2) (2*(l+1))*simplified (7/2) (2*(l+1):ℕ)*Y (2*(l+1):ℕ):=by
  rw [viaRelative,head2,show 3-2=(1:ℕ) by decide,next1 3 2 l]
  all_goals norm_num [a₀]

theorem actualResidual (l:ℕ):spectrum 3 3 l=weight (7/2) (2*l)*residue (7/2) (2*l:ℕ)/head₀ 3 3 (2*l):=by
  have H:=MellinOddKKClosedProjectedRecurrence.physical 3 3 l (by norm_num)
  norm_num only [Nat.cast_ofNat] at H
  rw [H]
  norm_num only [show (3:ℕ)+1=4 by decide,show 3-0=3 by decide,show 3-1=2 by decide,
    show 3-2=1 by decide,show (2:ℕ)+1=3 by decide,show (1:ℕ)+1=2 by decide,
    sum_range_succ,sum_range_zero,zero_add,Nat.add_zero]
  rw [source3,entry00,entry01,entry02,entry03,entry10,entry11,entry12,entry20,entry21]
  let J:=2*l
  rw [show 2*(l+1)=J+2 by unfold J;omega,show 2*(l+2)=(J+2)+2 by unfold J;omega,
    show 2*(l+3)=((J+2)+2)+2 by unfold J;omega,
    spin_weight (by norm_num:0<(7/2:ℚ)) ((J+2)+2),
    spin_weight (by norm_num:0<(7/2:ℚ)) (J+2),
    spin_weight (by norm_num:0<(7/2:ℚ)) J]
  unfold residue subLeading subFirst subSecond spinSix spinFour
  dsimp only [J]
  push_cast
  ring

theorem actualClosed (l:ℕ):spectrum 3 3 l=weight (7/2) (2*l)*closed (7/2) (2*l:ℕ)/head₀ 3 3 (2*l):=by
  rw [actualResidual,MellinOddRRAllOddChargeThreeThirdResidue.reduced (by positivity)]

#print axioms actualClosed
end
end AdS4CFT3.MellinOddRRAllOddChargeThreeThirdActual
