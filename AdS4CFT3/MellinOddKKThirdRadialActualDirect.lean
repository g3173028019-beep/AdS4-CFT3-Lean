import AdS4CFT3.MellinOddKKThirdRadialRelativeClosed
import AdS4CFT3.MellinOddKKSecondRadialActualAncestors
/-!
# Original third-inward absolute recurrence for every regular charge

This removes dependence on the pending historical normalized q=2
generic polynomial combine. The premise is only the exact
rational eight-term second inward reduction at the selected
charge, not a supplied spectrum or supplied primary. All nine
new physical ancestors use the true Ward relative transfer.
-/
namespace AdS4CFT3.MellinOddKKThirdRadialActualDirect
open Finset
open MellinOddKKChargeReadout (a₀ spectrum head₀)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKProjectedRadialRecursion (entry)
open MellinOddKKClosedProjectedRecurrence (exactSource)
open MellinOddKKRelativePhysicalTransfer (relative factored)
open MellinOddKKFirstRadialWeightShifts (radial_weight spin_weight)
open MellinOddKKFirstRadialPublishedFactor (X Y shiftA shiftJ angularDifference)
open MellinOddKKThirdRadialPrimaryFactor (X3 W3 source subLeading subFirst subSecond residue rate spinSix)
open MellinOddKKThirdRadialIntermediateShellForms (wave1 wave2)
open MellinOddKKSecondRadialPrimaryFactor (simplified spinFour)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
open MellinOddKKThirdRadialRelativeClosed
noncomputable section

def SecondReduction (p:ℚ):Prop:=∀J:ℕ,
    MellinOddKKSecondRadialPrimaryFactor.residue (a₀ p) J=simplified (a₀ p) J

theorem source3 (p l:ℕ) (hp:1<(p:ℚ)):exactSource p 3 l=weight (a₀ p) (2*l)*source (a₀ p) (2*l:ℕ):=by
  have A0:0<a₀ (p:ℚ):=by unfold a₀;linarith
  rw [MellinOddKKThirdRadialClosedSource.actual hp]
  rw [show a₀ (p:ℚ)+3=((a₀ p+1)+1)+1 by ring,
    radial_weight (by positivity:0<(a₀ (p:ℚ)+1)+1),
    radial_weight (by positivity:0<a₀ (p:ℚ)+1),radial_weight A0]
  unfold source rate
  ring

theorem head2 (p j:ℕ) (hp:1<(p:ℚ)) (E:SecondReduction p):
    spectrum p 2 j*head₀ p 2 (2*j)=weight (a₀ p) (2*j)*simplified (a₀ p) (2*j:ℕ):=by
  rw [MellinOddKKSecondRadialActualAncestors.actualResidual p j hp,E (2*j)]
  exact div_mul_cancel₀ _ (MellinOddKKFiniteWardWindow.head_pos hp 2 (2*j)).ne'

theorem viaRelative (p i j l:ℕ) (hp:1<(p:ℚ)):
    entry p 3 l i j=(spectrum p i j*head₀ p i (2*j))*relative p i j (3-i) l:=by
  unfold entry
  rw [←factored p i j (3-i) l hp]
  ring

theorem entry00 (p l:ℕ) (hp:1<(p:ℚ)):entry p 3 l 0 l=
    weight (a₀ p) (2*l)*X3 (a₀ p) (2*l:ℕ):=by
  rw [viaRelative p 0 l l hp,MellinOddKKSecondRadialActualAncestors.leadingHead p _ hp,show 3-0=(3:ℕ) by decide,same3 p 0 l hp]
  all_goals (norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,add_zero])

theorem entry01 (p l:ℕ) (hp:1<(p:ℚ)):entry p 3 l 0 (l+1)=
    weight (a₀ p) (2*(l+1))*wave1 (a₀ p) (2*(l+1):ℕ):=by
  rw [viaRelative p 0 (l+1) l hp,MellinOddKKSecondRadialActualAncestors.leadingHead p _ hp,show 3-0=(3:ℕ) by decide,next3 p 0 l hp]
  all_goals (norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,add_zero])

theorem entry02 (p l:ℕ) (hp:1<(p:ℚ)):entry p 3 l 0 (l+2)=
    weight (a₀ p) (2*(l+2))*wave2 (a₀ p) (2*(l+2):ℕ):=by
  rw [viaRelative p 0 (l+2) l hp,MellinOddKKSecondRadialActualAncestors.leadingHead p _ hp,show 3-0=(3:ℕ) by decide,third3 p 0 l hp]
  all_goals (norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,add_zero])

theorem entry03 (p l:ℕ) (hp:1<(p:ℚ)):entry p 3 l 0 (l+3)=
    weight (a₀ p) (2*(l+3))*W3 (2*(l+3):ℕ):=by
  rw [viaRelative p 0 (l+3) l hp,MellinOddKKSecondRadialActualAncestors.leadingHead p _ hp,show 3-0=(3:ℕ) by decide,fourth3 p 0 l hp]
  all_goals (norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,add_zero])

theorem entry10 (p l:ℕ) (hp:1<(p:ℚ)):entry p 3 l 1 l=
    weight (a₀ p) (2*l)*angularDifference (a₀ p) (2*l:ℕ)*highest (a₀ p+1) (2*l:ℕ):=by
  rw [viaRelative p 1 l l hp,MellinOddKKSecondRadialActualAncestors.firstHead p _ hp,show 3-1=(2:ℕ) by decide,same2 p 1 l hp]
  all_goals (norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,add_zero])

theorem entry11 (p l:ℕ) (hp:1<(p:ℚ)):entry p 3 l 1 (l+1)=
    weight (a₀ p) (2*(l+1))*angularDifference (a₀ p) (2*(l+1):ℕ)*middle (a₀ p+1) (2*(l+1):ℕ):=by
  rw [viaRelative p 1 (l+1) l hp,MellinOddKKSecondRadialActualAncestors.firstHead p _ hp,show 3-1=(2:ℕ) by decide,next2 p 1 l]
  all_goals (norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,add_zero])

theorem entry12 (p l:ℕ) (hp:1<(p:ℚ)):entry p 3 l 1 (l+2)=
    weight (a₀ p) (2*(l+2))*angularDifference (a₀ p) (2*(l+2):ℕ)*lowest (2*(l+2):ℕ):=by
  rw [viaRelative p 1 (l+2) l hp,MellinOddKKSecondRadialActualAncestors.firstHead p _ hp,show 3-1=(2:ℕ) by decide,third2 p 1 l]
  all_goals (norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,add_zero])

theorem entry20 (p l:ℕ) (hp:1<(p:ℚ)) (E:SecondReduction p):entry p 3 l 2 l=
    weight (a₀ p) (2*l)*simplified (a₀ p) (2*l:ℕ)*X (a₀ p+2) (2*l:ℕ):=by
  rw [viaRelative p 2 l l hp,head2 p _ hp E,show 3-2=(1:ℕ) by decide,same1 p 2 l hp]
  all_goals (norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,add_zero])

theorem entry21 (p l:ℕ) (hp:1<(p:ℚ)) (E:SecondReduction p):entry p 3 l 2 (l+1)=
    weight (a₀ p) (2*(l+1))*simplified (a₀ p) (2*(l+1):ℕ)*Y (2*(l+1):ℕ):=by
  rw [viaRelative p 2 (l+1) l hp,head2 p _ hp E,show 3-2=(1:ℕ) by decide,next1 p 2 l]
  all_goals (norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,add_zero])

theorem actualResidual (p l:ℕ) (hp:1<(p:ℚ)) (E:SecondReduction p):
    spectrum p 3 l=weight (a₀ p) (2*l)*residue (a₀ p) (2*l:ℕ)/head₀ p 3 (2*l):=by
  have A0:0<a₀ (p:ℚ):=by unfold a₀;linarith
  rw [MellinOddKKClosedProjectedRecurrence.physical p 3 l hp]
  norm_num only [show (3:ℕ)+1=4 by decide,show 3-0=3 by decide,show 3-1=2 by decide,
    show 3-2=1 by decide,show (2:ℕ)+1=3 by decide,show (1:ℕ)+1=2 by decide,
    sum_range_succ,sum_range_zero,zero_add,Nat.add_zero]
  rw [source3 p l hp,entry00 p l hp,entry01 p l hp,entry02 p l hp,entry03 p l hp,
    entry10 p l hp,entry11 p l hp,entry12 p l hp,entry20 p l hp E,entry21 p l hp E]
  let J:=2*l
  rw [show 2*(l+1)=J+2 by unfold J;omega,show 2*(l+2)=(J+2)+2 by unfold J;omega,
    show 2*(l+3)=((J+2)+2)+2 by unfold J;omega,
    spin_weight A0 ((J+2)+2),spin_weight A0 (J+2),spin_weight A0 J]
  unfold residue subLeading subFirst subSecond spinSix spinFour
  dsimp only [J]
  push_cast
  ring

#print axioms actualResidual
end
end AdS4CFT3.MellinOddKKThirdRadialActualDirect
