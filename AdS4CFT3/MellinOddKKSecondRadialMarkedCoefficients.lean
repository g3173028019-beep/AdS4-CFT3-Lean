import AdS4CFT3.MellinOddKKFirstRadialMarkedCoefficients
/-!
# Quartic column marker of the original second-depth Mack shell

At descendant d=2 and r=0, the column profile is a degree-four
polynomial in the Newton node. All five actual surviving marked
coefficients are calculated with their binomial multiplicities.
This is the next analytic descendant step beyond the proved
two-wave first-depth block, with no finite-spin extrapolation.
-/
namespace AdS4CFT3.MellinOddKKSecondRadialMarkedCoefficients
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKBandLimitedDescendant (coeff)
open MellinOddKKDescendantColumnMarker (delta)
open MellinOddKKDescendantColumnProfile (profile)
noncomputable section

theorem choose_general (J k:ℕ):(J.choose k:ℚ)=(J.descFactorial k:ℚ)/(k.factorial:ℚ):=by
  apply (eq_div_iff (by positivity)).mpr
  have H:((J.descFactorial k:ℕ):ℚ)=(k.factorial:ℚ)*(J.choose k:ℚ):=by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose J k
  linear_combination -H

theorem choose_three (J:ℕ) (h:3≤J):(J.choose 3:ℚ)=J*(J-1)*(J-2)/6:=by
  rw [choose_general]
  norm_num only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.mul_one,Nat.cast_mul,Nat.factorial_succ,
    Nat.factorial_zero,Nat.cast_ofNat,Nat.cast_one,Nat.sub_zero]
  rw [Nat.cast_sub (by omega:2≤J),Nat.cast_sub (by omega:1≤J)]
  norm_num <;> ring

theorem choose_four (J:ℕ) (h:4≤J):(J.choose 4:ℚ)=J*(J-1)*(J-2)*(J-3)/24:=by
  rw [choose_general]
  norm_num only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.mul_one,Nat.cast_mul,Nat.factorial_succ,
    Nat.factorial_zero,Nat.cast_ofNat,Nat.cast_one,Nat.sub_zero]
  rw [Nat.cast_sub (by omega:3≤J),Nat.cast_sub (by omega:2≤J),Nat.cast_sub (by omega:1≤J)]
  norm_num <;> ring

theorem jzero {A:ℚ} (hA:0<A) (J:ℕ):coeff J 2 0 A=(A+J)*(A+J+1)/(A*(A+1)):=by
  norm_num [coeff,delta,profile,poch]
  field_simp <;> ring

theorem jone {A:ℚ} (hA:0<A) (J:ℕ):
    coeff J 2 1 A=2*J*(A+J)*(J-1)/(A^2*(A+1)):=by
  norm_num [coeff,delta,profile,poch,sum_range_succ]
  field_simp <;> ring

theorem jtwo {A:ℚ} (hA:0<A) (J:ℕ) (h:2≤J):
    coeff J 2 2 A= -J*(J-1)*(2*A^2+2*A*J+2*A-J^2+7*J-6)/(A^2*(A+1)^2):=by
  have H:=MellinOddKKFirstRadialMarkedCoefficients.choose_twice J h
  norm_num [coeff,delta,profile,poch,sum_range_succ]
  rw [show (J.choose 2:ℚ)=J*(J-1)/2 by linarith]
  field_simp <;> ring

theorem jthree {A:ℚ} (hA:0<A) (J:ℕ) (h:3≤J):
    coeff J 2 3 A= -2*J*(J-3)*(J-2)*(J-1)/(A^2*(A+1)^2):=by
  norm_num [coeff,delta,profile,poch,sum_range_succ]
  rw [choose_three J h]
  field_simp <;> ring

theorem jfour {A:ℚ} (hA:0<A) (J:ℕ) (h:4≤J):
    coeff J 2 4 A=J*(J-3)*(J-2)*(J-1)/(A^2*(A+1)^2):=by
  norm_num [coeff,delta,profile,poch,sum_range_succ]
  rw [choose_four J h]
  rw [show Nat.choose 4 2=6 by decide]
  field_simp <;> ring

#print axioms jfour
end
end AdS4CFT3.MellinOddKKSecondRadialMarkedCoefficients
