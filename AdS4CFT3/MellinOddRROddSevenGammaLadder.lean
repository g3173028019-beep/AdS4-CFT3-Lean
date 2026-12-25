import AdS4CFT3.MellinOddRROddSevenWeight
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
/-!
# Absolute Gamma normalizations of the literal first-odd RR source

At m=7/2 the single and double pole have the same radial
Gamma factor. At n=k+3/2 the remaining signed Gamma ladder
is exactly pi*w(k), including its negative first term.
The radial residue of the Mellin measure has Gamma(-5/2)^2
and the contour residue sign -1/2. These are original
normalizations, before the distinct physical dDisc scaling.
-/
namespace AdS4CFT3.MellinOddRROddSevenGammaLadder
open Real
open MellinOddKKCompositionQuadrature (poch)
open MellinOddRROddSevenWeight (w)
noncomputable section

theorem half (k:ℕ):Gamma ((k:ℝ)+1/2)=(poch (1/2) k:ℝ)*sqrt π:=by
  induction k with
  | zero=>simp only [Nat.cast_zero,zero_add,poch,Rat.cast_one,one_mul];exact Gamma_one_half_eq
  | succ k ih=>
    rw [Nat.cast_succ,show (k:ℝ)+1+1/2=(k+1/2)+1 by ring,
      Gamma_add_one (by positivity),ih,poch]
    push_cast;ring

theorem denominator (k:ℕ):((k:ℝ)-1/2)≠0:=by
  cases k with
  | zero=>norm_num
  | succ k=>push_cast;linarith [Nat.cast_nonneg (α:=ℝ) k]

theorem upper (k:ℕ):Gamma ((k:ℝ)+3/2)=((k:ℝ)+1/2)*Gamma ((k:ℝ)+1/2):=by
  rw [show (k:ℝ)+3/2=k+1/2+1 by ring,Gamma_add_one (by positivity)]

theorem lower (k:ℕ):Gamma ((k:ℝ)-1/2)=Gamma ((k:ℝ)+1/2)/((k:ℝ)-1/2):=by
  rw [show (k:ℝ)+1/2=k-1/2+1 by ring,Gamma_add_one (denominator k),mul_div_cancel_left₀ _ (denominator k)]

theorem signed_ladder (k:ℕ):
    Gamma ((k:ℝ)+3/2)*Gamma ((k:ℝ)-1/2)/
      (Gamma ((k:ℝ)+1)*Gamma ((k:ℝ)+4))=π*(w k:ℝ):=by
  rw [upper,lower,half,show (k:ℝ)+4=((k+3:ℕ):ℝ)+1 by push_cast;ring,
    Gamma_nat_eq_factorial,Gamma_nat_eq_factorial]
  have E:w k=(poch (1/2) k^2/((k.factorial:ℚ)*((k+3).factorial:ℚ)))*
    ((k:ℚ)+1/2)/((k:ℚ)-1/2):=rfl
  rw [E]
  push_cast
  rw [show ((k:ℝ)+1/2)*(↑(poch (1/2) k)*sqrt π)*
    (↑(poch (1/2) k)*sqrt π/((k:ℝ)-1/2))=
    ((k:ℝ)+1/2)*(↑(poch (1/2) k))^2*(sqrt π)^2/((k:ℝ)-1/2) by ring,
    sq_sqrt pi_pos.le]
  ring

theorem half_seven:Gamma (7/2:ℝ)=15/8*sqrt π:=by
  have H:=half 3
  norm_num [poch] at H
  convert H using 1 <;> ring

theorem half_negative_one:Gamma (-1/2:ℝ)= -2*sqrt π:=by
  have H:=Gamma_add_one (show (-1/2:ℝ)≠0 by norm_num)
  rw [show (-1/2:ℝ)+1=1/2 by norm_num,Gamma_one_half_eq] at H
  linarith

theorem half_negative_three:Gamma (-3/2:ℝ)=4/3*sqrt π:=by
  have H:=Gamma_add_one (show (-3/2:ℝ)≠0 by norm_num)
  rw [show (-3/2:ℝ)+1= -1/2 by norm_num,half_negative_one] at H
  linarith

theorem half_negative_five:Gamma (-5/2:ℝ)= -8/15*sqrt π:=by
  have H:=Gamma_add_one (show (-5/2:ℝ)≠0 by norm_num)
  rw [show (-5/2:ℝ)+1= -3/2 by norm_num,half_negative_three] at H
  linarith

theorem common_radial:sqrt π*Gamma (7/2)/Gamma 3=15*π/16:=by
  rw [half_seven,show (3:ℝ)=((2:ℕ):ℝ)+1 by norm_num,Gamma_nat_eq_factorial]
  norm_num [Nat.factorial]
  nlinarith [sq_sqrt pi_pos.le]

theorem contour_factor:(-1/2:ℝ)*Gamma (-5/2)^2= -32*π/225:=by
  rw [half_negative_five]
  nlinarith [sq_sqrt pi_pos.le]

theorem raw_resolvent_factor:
    (sqrt π*Gamma (7/2)/Gamma 3)*(945/4*π)*
      ((-1/2:ℝ)*Gamma (-5/2)^2)*(-1/2)=63*π^3/4:=by
  rw [common_radial,contour_factor]
  ring

theorem barnes_norm:3*Gamma (7/2)^2/(16*Gamma 6)=45*π/8192:=by
  rw [half_seven,show (6:ℝ)=((5:ℕ):ℝ)+1 by norm_num,Gamma_nat_eq_factorial]
  norm_num [Nat.factorial]
  nlinarith [sq_sqrt pi_pos.le]

#print axioms signed_ladder
#print axioms raw_resolvent_factor
#print axioms barnes_norm
end
end AdS4CFT3.MellinOddRROddSevenGammaLadder
