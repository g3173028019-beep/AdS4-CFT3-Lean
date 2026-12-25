import AdS4CFT3.MellinOddKKSecondRadialMarkedCoefficients
/-!
# Sextic Newton marker of the genuine third-depth Mack column

The third-depth column profile has six actual forward-difference
orders. These explicit coefficients follow from the original
Pochhammer profile and exact binomial multiplicities for every
regular charge and spin J≥6. They are used in the two remaining
intermediate d=3 physical waves, not sampled spin values.
-/
namespace AdS4CFT3.MellinOddKKThirdRadialMarkedCoefficients
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKBandLimitedDescendant (coeff)
open MellinOddKKDescendantColumnMarker (delta)
open MellinOddKKDescendantColumnProfile (profile)
open MellinOddKKSecondRadialMarkedCoefficients (choose_general choose_three choose_four)
noncomputable section

theorem choose_five (J:ℕ) (h:5≤J):
    (J.choose 5:ℚ)=J*(J-1)*(J-2)*(J-3)*(J-4)/120:=by
  rw [choose_general]
  norm_num only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.mul_one,Nat.cast_mul,Nat.factorial_succ,
    Nat.factorial_zero,Nat.cast_ofNat,Nat.cast_one,Nat.sub_zero]
  rw [Nat.cast_sub (by omega:4≤J),Nat.cast_sub (by omega:3≤J),
      Nat.cast_sub (by omega:2≤J),Nat.cast_sub (by omega:1≤J)]
  norm_num <;> ring

theorem choose_six (J:ℕ) (h:6≤J):
    (J.choose 6:ℚ)=J*(J-1)*(J-2)*(J-3)*(J-4)*(J-5)/720:=by
  rw [choose_general]
  norm_num only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.mul_one,Nat.cast_mul,Nat.factorial_succ,
    Nat.factorial_zero,Nat.cast_ofNat,Nat.cast_one,Nat.sub_zero]
  rw [Nat.cast_sub (by omega:5≤J),Nat.cast_sub (by omega:4≤J),Nat.cast_sub (by omega:3≤J),
      Nat.cast_sub (by omega:2≤J),Nat.cast_sub (by omega:1≤J)]
  norm_num <;> ring

def c0 (A J:ℚ):ℚ:=(A+J)*(A+J+1)*(A+J+2)/(A*(A+1)*(A+2))
def c1 (A J:ℚ):ℚ:=3*J*(A+J)*(J-1)*(A+J+1)/(A^2*(A+1)*(A+2))
def c2 (A J:ℚ):ℚ:=-3*J*(A+J)*(J-1)*(A^2+A*J+2*A-J^2+6*J-5)/
  (A^2*(A+1)^2*(A+2))
def c3 (A J:ℚ):ℚ:=-J*(J-3)*(J-2)*(J-1)*(6*A^2+6*A*J+12*A-J^2+21*J-20)/
  (A^2*(A+1)^2*(A+2)^2)
def c4 (A J:ℚ):ℚ:=3*J*(J-3)*(J-2)*(J-1)*(A^2+A*J+2*A-J^2+11*J-20)/
  (A^2*(A+1)^2*(A+2)^2)
def c5 (A J:ℚ):ℚ:=3*J*(J-5)*(J-4)*(J-3)*(J-2)*(J-1)/
  (A^2*(A+1)^2*(A+2)^2)
def c6 (A J:ℚ):ℚ:=-J*(J-5)*(J-4)*(J-3)*(J-2)*(J-1)/
  (A^2*(A+1)^2*(A+2)^2)

theorem zero {A:ℚ} (hA:0<A) (J:ℕ):coeff J 3 0 A=c0 A J:=by
  norm_num [coeff,delta,profile,poch,c0]
  field_simp (disch:=positivity) <;> ring

theorem one {A:ℚ} (hA:0<A) (J:ℕ):coeff J 3 1 A=c1 A J:=by
  norm_num [coeff,delta,profile,poch,sum_range_succ,c1]
  field_simp (disch:=positivity) <;> ring

theorem two {A:ℚ} (hA:0<A) (J:ℕ) (H:2≤J):coeff J 3 2 A=c2 A J:=by
  norm_num [coeff,delta,profile,poch,sum_range_succ,c2]
  have T:=MellinOddKKFirstRadialMarkedCoefficients.choose_twice J H
  have U:(J.choose 2:ℚ)=J*(J-1)/2:=by linarith
  rw [U]
  field_simp (disch:=positivity) <;> ring

theorem three {A:ℚ} (hA:0<A) (J:ℕ) (H:3≤J):coeff J 3 3 A=c3 A J:=by
  norm_num [coeff,delta,profile,poch,sum_range_succ,c3]
  rw [choose_three J H]
  field_simp (disch:=positivity) <;> ring

theorem four {A:ℚ} (hA:0<A) (J:ℕ) (H:4≤J):coeff J 3 4 A=c4 A J:=by
  norm_num [coeff,delta,profile,poch,sum_range_succ,c4]
  rw [choose_four J H]
  rw [show Nat.choose 4 2=6 by decide]
  field_simp (disch:=positivity) <;> ring

theorem five {A:ℚ} (hA:0<A) (J:ℕ) (H:5≤J):coeff J 3 5 A=c5 A J:=by
  norm_num [coeff,delta,profile,poch,sum_range_succ,c5]
  rw [choose_five J H]
  norm_num [Nat.choose_succ_succ]
  field_simp (disch:=positivity) <;> ring

theorem six {A:ℚ} (hA:0<A) (J:ℕ) (H:6≤J):coeff J 3 6 A=c6 A J:=by
  norm_num [coeff,delta,profile,poch,sum_range_succ,c6]
  rw [choose_six J H]
  norm_num [Nat.choose_succ_succ]
  field_simp (disch:=positivity) <;> ring

#print axioms six
end
end AdS4CFT3.MellinOddKKThirdRadialMarkedCoefficients
