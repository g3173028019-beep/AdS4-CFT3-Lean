import AdS4CFT3.MellinOddKKSpinningFreeNorm
import AdS4CFT3.MellinOddKKFirstRadialWeightShifts
import AdS4CFT3.MellinOddKKCenteredBetaMoments
/-!
# Independently normalized pure Einstein tree cut at the first odd twist

The first odd threshold has only p=3. Use the actual leading
Ward spectrum, its already established absolute angular
weight/normalized head identity, and the independent spinning
generalized-free Gram norm. Restore the original absolute
[0040] head using its p=3 scalar normalization. The exact
all-spin rational target is obtained independently of RRfinal.
-/
namespace AdS4CFT3.MellinOddRROddSevenTreeNormalization
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKCenteredBetaMoments (one_poch)
open MellinOddKKFirstRadialWeightShifts (poch_shift)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKChargeReadout (head₀ ward₀ spectrum a₀)
open MellinOddKKFiniteTwistCutFrame (free gravity)
open MellinOddKKSpinningFreeNorm (spin)
noncomputable section

theorem norm_scalar:free 0 0=(8/7:ℚ):=by
  norm_num [free,MellinOddKKFiniteTwistCutFrame.normShell,MellinOddKKFiniteTwistCutFrame.h,
    MellinOddKKFiniteTwistCutFrame.f,Nat.doubleFactorial,Nat.factorial]

theorem norm_spin (J:ℕ):spin 0 0 J=(8/7:ℚ)*(2*(J:ℚ)+1)*(J+5)/5:=by
  unfold spin MellinOddKKSpinningFreeNorm.factor
  rw [norm_scalar]
  norm_num [MellinOddKKSpinningFreeNorm.coord]
  rw [show (6:ℚ)=5+1 by norm_num,poch_shift (by norm_num:0<(5:ℚ))]
  field_simp (disch:=first | positivity | exact
    (MellinOddKKPrimaryAngularNormalization.positive (by norm_num) _).ne') <;> ring

theorem shift_half (J:ℕ):
    poch (7/2) J=poch (1/2) J*((J:ℚ)+1/2)*(J+3/2)*(J+5/2)/(15/8):=by
  rw [show (7/2:ℚ)=5/2+1 by norm_num,poch_shift (by norm_num:0<(5/2:ℚ)),
    show (5/2:ℚ)=3/2+1 by norm_num,poch_shift (by norm_num:0<(3/2:ℚ)),
    show (3/2:ℚ)=1/2+1 by norm_num,poch_shift (by norm_num:0<(1/2:ℚ))]
  ring

theorem shift_three (J:ℕ):poch 3 J=(J.factorial:ℚ)*(J+1)*(J+2)/2:=by
  rw [show (3:ℚ)=2+1 by norm_num,poch_shift (by norm_num:0<(2:ℚ)),
    show (2:ℚ)=1+1 by norm_num,poch_shift (by norm_num:0<(1:ℚ)),one_poch]
  ring

theorem shift_four (J:ℕ):poch 4 J=(J.factorial:ℚ)*(J+1)*(J+2)*(J+3)/6:=by
  rw [show (4:ℚ)=3+1 by norm_num,poch_shift (by norm_num:0<(3:ℚ)),shift_three]
  ring

theorem leading_ratio (J:ℕ):weight (a₀ 3) J/head₀ 3 0 J=(2*(J:ℚ)+1)/(J+1):=by
  unfold weight head₀ a₀
  norm_num only [Nat.cast_zero,Nat.mul_zero,Nat.zero_add,mul_zero,add_zero,show (3+4:ℚ)/2=7/2 by norm_num,
    show (7/2:ℚ)+1/2=4 by norm_num]
  rw [shift_half,shift_four]
  unfold ward₀
  norm_num
  field_simp (disch:=first | positivity | exact (positive (by norm_num) _).ne') <;> ring

theorem original (l:ℕ):spectrum 3 0 l=(2*((2*l:ℕ):ℚ)+1)/(((2*l:ℕ):ℚ)+1):=by
  have H:=MellinOddKKFirstRadialWeightShifts.leading 3 l (by norm_num)
  norm_num only [Nat.cast_ofNat] at H
  rw [H,leading_ratio]

def absHead (J:ℕ):ℚ:=head₀ 3 0 J*(ward₀ 3 0/4^7)
def vertex (J:ℕ):ℚ:=gravity 0*((2*(J:ℚ)+1)/(J+1))
def cut (J:ℕ):ℚ:=2*(vertex J)^2/spin 0 0 J*absHead J
def shape (J:ℕ):ℚ:=poch (7/2) J/(4^J*poch 3 J*((J:ℚ)+1)*((J:ℚ)+3)*((J:ℚ)+5))

theorem tree_value (J:ℕ):vertex J= -576*(2*(J:ℚ)+1)/(J+1):=by
  unfold vertex gravity MellinOddKKFiniteTwistCutFrame.h MellinOddKKFiniteTwistCutFrame.f
  norm_num [Nat.doubleFactorial,Nat.factorial]
  ring

theorem exact (J:ℕ):cut J=7560*shape J:=by
  unfold cut shape absHead
  rw [norm_spin,tree_value,shift_half,shift_three]
  unfold head₀ ward₀
  norm_num only [Nat.cast_zero,Nat.mul_zero,Nat.zero_add,mul_zero,add_zero,pow_zero,one_mul,
    show (4:ℚ)^7=16384 by norm_num]
  norm_num
  field_simp (disch:=first | positivity | exact (positive (by norm_num) _).ne') <;> ring

theorem physical (l:ℕ):cut (2*l)=
    2*(gravity 0*spectrum 3 0 l)^2/spin 0 0 (2*l)*absHead (2*l):=by
  unfold cut vertex
  rw [original l]

#print axioms exact
#print axioms physical
end
end AdS4CFT3.MellinOddRROddSevenTreeNormalization
