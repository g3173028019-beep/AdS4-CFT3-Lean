import AdS4CFT3.MellinOddKKThirdRadialPrimaryFactor
import AdS4CFT3.MellinOddKKThirdRadialClippedActual
import AdS4CFT3.MellinOddKKLowestWaveClosedAllDepth
import AdS4CFT3.MellinOddKKRelativePhysicalTransfer
import AdS4CFT3.MellinOddKKRelativeSpinSource
/-!
# Attach the explicit third-depth waves to the original relative transfer

The common physical head is canceled only after proving it is
nonzero. The all-depth diagonal and lowest forms, the two
intermediate waves including independent clipped spin endpoints,
and the earlier first/second depth formulas now supply all
nine actual q=3 ancestors.
-/
namespace AdS4CFT3.MellinOddKKThirdRadialRelativeClosed
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKChargeReadout (a₀ head₀)
open MellinOddKKRelativePhysicalTransfer (relative)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKThirdRadialPrimaryFactor (X3 W3 rate spinSix)
open MellinOddKKFirstRadialPublishedFactor (X Y shiftA shiftJ)
open MellinOddKKSecondRadialPrimaryFactor (spinFour)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
open MellinOddKKThirdRadialIntermediateShellForms (wave1 wave2)
noncomputable section

theorem diagonal1 {A:ℚ} (hA:1/2<A) (J:ℕ):
    MellinOddKKSameSpinClosedAllDepth.closed A J 1=X A J:=by
  unfold MellinOddKKSameSpinClosedAllDepth.closed X
  norm_num [poch]
  have A0:0<A:=by linarith
  have J0:0≤(J:ℚ):=by positivity
  field_simp (disch:=first | positivity | linarith) <;> ring

theorem diagonal2 {A:ℚ} (hA:1/2<A) (J:ℕ):
    MellinOddKKSameSpinClosedAllDepth.closed A J 2=highest A J:=by
  unfold MellinOddKKSameSpinClosedAllDepth.closed highest
  norm_num [poch]
  have A0:0<A:=by linarith
  have J0:0≤(J:ℚ):=by positivity
  field_simp (disch:=first | positivity | linarith) <;> ring

theorem diagonal3 {A:ℚ} (hA:1/2<A) (J:ℕ):
    MellinOddKKSameSpinClosedAllDepth.closed A J 3=X3 A J:=by
  unfold MellinOddKKSameSpinClosedAllDepth.closed X3
  norm_num [poch]
  have A0:0<A:=by linarith
  have J0:0≤(J:ℚ):=by positivity
  field_simp (disch:=first | positivity | linarith) <;> ring

theorem low3 (J:ℕ) (H:6≤J):
    MellinOddKKLowestWaveClosedAllDepth.lowest J 3=W3 J:=by
  unfold MellinOddKKLowestWaveClosedAllDepth.lowest W3
  norm_num [poch,Nat.descFactorial_succ]
  simp only [Nat.cast_sub (by omega:1≤J),Nat.cast_sub (by omega:2≤J),
    Nat.cast_sub (by omega:3≤J),Nat.cast_sub (by omega:4≤J),Nat.cast_sub (by omega:5≤J)]
  have J0:(6:ℚ)≤J:=by exact_mod_cast H
  field_simp (disch:=first | positivity | linarith) <;> ring

theorem rate3 {A:ℚ} (hA:0<A) (J:ℕ):
    MellinOddKKRelativeSpinSource.radial A J 3=rate A J:=by
  unfold MellinOddKKRelativeSpinSource.radial rate shiftA
  norm_num [poch]
  field_simp (disch:=positivity) <;> ring

theorem spin1 {A:ℚ} (hA:0<A) (J:ℕ):
    MellinOddKKRelativeSpinSource.spin A J 1=shiftJ A J:=by
  unfold MellinOddKKRelativeSpinSource.spin shiftJ
  norm_num [poch]
  field_simp (disch:=positivity) <;> ring

theorem spin2 {A:ℚ} (hA:0<A) (J:ℕ):
    MellinOddKKRelativeSpinSource.spin A J 2=spinFour A J:=by
  unfold MellinOddKKRelativeSpinSource.spin spinFour shiftJ
  norm_num [poch]
  field_simp (disch:=positivity) <;> ring

theorem spin3 {A:ℚ} (hA:0<A) (J:ℕ):
    MellinOddKKRelativeSpinSource.spin A J 3=spinSix A J:=by
  unfold MellinOddKKRelativeSpinSource.spin spinSix spinFour shiftJ
  norm_num [poch]
  field_simp (disch:=positivity) <;> ring

theorem same1 (p i l:ℕ) (hp:1<(p:ℚ)):
    relative p i l 1 l=X (a₀ p+i) (2*l:ℕ):=by
  unfold relative
  dsimp only
  rw [ite_eq_left rfl,diagonal1 (by unfold a₀;linarith [Nat.cast_nonneg (α:=ℚ) i])]

theorem same2 (p i l:ℕ) (hp:1<(p:ℚ)):
    relative p i l 2 l=highest (a₀ p+i) (2*l:ℕ):=by
  unfold relative
  dsimp only
  rw [ite_eq_left rfl,diagonal2 (by unfold a₀;linarith [Nat.cast_nonneg (α:=ℚ) i])]

theorem same3 (p i l:ℕ) (hp:1<(p:ℚ)):
    relative p i l 3 l=X3 (a₀ p+i) (2*l:ℕ):=by
  unfold relative
  dsimp only
  rw [ite_eq_left rfl,diagonal3 (by unfold a₀;linarith [Nat.cast_nonneg (α:=ℚ) i])]

theorem next1 (p i l:ℕ):
    relative p i (l+1) 1 l=Y (2*(l+1):ℕ):=by
  unfold relative
  dsimp only
  rw [ite_eq_right (by omega),ite_eq_left (by omega)]

theorem next2 (p i l:ℕ):
    relative p i (l+1) 2 l=middle (a₀ p+i) (2*(l+1):ℕ):=by
  unfold relative
  dsimp only
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]

theorem third2 (p i l:ℕ):
    relative p i (l+2) 2 l=lowest (2*(l+2):ℕ):=by
  unfold relative
  dsimp only
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]

theorem next3 (p i l:ℕ) (hp:1<(p:ℚ)):
    relative p i (l+1) 3 l=wave1 (a₀ p+i) (2*(l+1):ℕ):=by
  have F:=MellinOddKKRelativePhysicalTransfer.factored p i (l+1) 3 l hp
  have T:transfer p i (2*(l+1)) 3 (2*l)=head₀ p i (2*(l+1))*wave1 (a₀ p+i) (2*(l+1):ℕ):=by
    simpa only [Nat.add_sub_cancel] using MellinOddKKThirdRadialClippedActual.actual_one p i (l+1) hp (by omega)
  rw [T] at F
  exact (mul_right_inj' (MellinOddKKFiniteWardWindow.head_pos hp i _).ne').mp F

theorem third3 (p i l:ℕ) (hp:1<(p:ℚ)):
    relative p i (l+2) 3 l=wave2 (a₀ p+i) (2*(l+2):ℕ):=by
  have F:=MellinOddKKRelativePhysicalTransfer.factored p i (l+2) 3 l hp
  have T:transfer p i (2*(l+2)) 3 (2*l)=head₀ p i (2*(l+2))*wave2 (a₀ p+i) (2*(l+2):ℕ):=by
    simpa only [Nat.add_sub_cancel] using MellinOddKKThirdRadialClippedActual.actual_two p i (l+2) hp (by omega)
  rw [T] at F
  exact (mul_right_inj' (MellinOddKKFiniteWardWindow.head_pos hp i _).ne').mp F

theorem fourth3 (p i l:ℕ) (hp:1<(p:ℚ)):
    relative p i (l+3) 3 l=W3 (2*(l+3):ℕ):=by
  have F:=MellinOddKKRelativePhysicalTransfer.factored p i (l+3) 3 l hp
  have T:transfer p i (2*(l+3)) 3 (2*l)=head₀ p i (2*(l+3))*W3 (2*(l+3):ℕ):=by
    have E:=MellinOddKKLowestWaveClosedAllDepth.actual p i (l+3) 3 hp (by omega)
    rw [Nat.add_sub_cancel,low3 (2*(l+3)) (by omega)] at E
    exact E
  rw [T] at F
  exact (mul_right_inj' (MellinOddKKFiniteWardWindow.head_pos hp i _).ne').mp F

#print axioms fourth3
end
end AdS4CFT3.MellinOddKKThirdRadialRelativeClosed
