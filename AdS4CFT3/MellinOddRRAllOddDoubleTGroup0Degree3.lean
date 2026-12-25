import AdS4CFT3.MellinOddKKCompositionQuadrature
/-!
# Literal all-odd RR source DoubleT, denominator group 0, t-degree 3
ACR 2207.11138v3 public 3dnotebook2.nb SHA256 ee2c73fcd4309124681b68c563cff36afa82d814fe5c5d28403bbb2a0efdf661.
Every nonzero bivariate source monomial is retained by original source index.
Its monic s-denominator is: 1.
The exact rational coefficient receipt uses common integer denominators only within each s-degree.
-/
namespace AdS4CFT3.MellinOddRRAllOddDoubleTGroup0Degree3
open Finset
noncomputable section
def numerator : ℕ→ℤ
  | 0=>(1583883:ℤ) + (352422:ℤ) + (-3733835:ℤ) + (3161934:ℤ) + (939946:ℤ) + (2458450:ℤ) + (4762800:ℤ)
  | 1=>(-5332320:ℤ) + (-8520120:ℤ) + (28882595:ℤ) + (-19759167:ℤ) + (-4784668:ℤ) + (-14165500:ℤ) + (-23679180:ℤ)
  | 2=>(-2725380:ℤ) + (20053950:ℤ) + (-52442635:ℤ) + (33234459:ℤ) + (7255556:ℤ) + (26252150:ℤ) + (31628100:ℤ)
  | 3=>(840294:ℤ) + (-559034:ℤ) + (5877935:ℤ) + (-5469925:ℤ) + (-243320:ℤ) + (-4095750:ℤ) + (-3649800:ℤ)
  | 4=>(-21063:ℤ) + (-167762:ℤ) + (-161455:ℤ) + (377880:ℤ) + (145825:ℤ) + (173425:ℤ)
  | 5=>(6356:ℤ) + (917:ℤ) + (-9557:ℤ) + (-1160:ℤ) + (-3444:ℤ)
  | 6=>(-10:ℤ) + (15:ℤ) + (5:ℤ)
  | _=>0
def denominator : ℕ→ℕ
  | 0=>35840
  | 1=>107520
  | 2=>215040
  | 3=>71680
  | 4=>17920
  | 5=>3584
  | 6=>128
  | _=>1
def coefficient (k:ℕ):ℚ:=(numerator k:ℚ)/(denominator k:ℚ)
def value (s:ℚ):ℚ:=∑i∈range 7,coefficient i*s^i

theorem coeff0:coefficient 0=(8505:ℚ)/32:=by norm_num [coefficient,numerator,denominator]
theorem coeff1:coefficient 1=(-56379:ℚ)/128:=by norm_num [coefficient,numerator,denominator]
theorem coeff2:coefficient 2=(75305:ℚ)/256:=by norm_num [coefficient,numerator,denominator]
theorem coeff3:coefficient 3=(-13035:ℚ)/128:=by norm_num [coefficient,numerator,denominator]
theorem coeff4:coefficient 4=(4955:ℚ)/256:=by norm_num [coefficient,numerator,denominator]
theorem coeff5:coefficient 5=(-123:ℚ)/64:=by norm_num [coefficient,numerator,denominator]
theorem coeff6:coefficient 6=(5:ℚ)/64:=by norm_num [coefficient,numerator,denominator]

theorem actual (s:ℚ):value s=((5:ℚ)/64)*s^6+((-123:ℚ)/64)*s^5+((4955:ℚ)/256)*s^4+((-13035:ℚ)/128)*s^3+((75305:ℚ)/256)*s^2+((-56379:ℚ)/128)*s+((8505:ℚ)/32):=by
  unfold value
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  rw [coeff0,coeff1,coeff2,coeff3,coeff4,coeff5,coeff6]
  ring
#print axioms actual
end
end AdS4CFT3.MellinOddRRAllOddDoubleTGroup0Degree3
