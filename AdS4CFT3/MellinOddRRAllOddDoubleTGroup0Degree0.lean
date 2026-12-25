import AdS4CFT3.MellinOddKKCompositionQuadrature
/-!
# Literal all-odd RR source DoubleT, denominator group 0, t-degree 0
ACR 2207.11138v3 public 3dnotebook2.nb SHA256 ee2c73fcd4309124681b68c563cff36afa82d814fe5c5d28403bbb2a0efdf661.
Every nonzero bivariate source monomial is retained by original source index.
Its monic s-denominator is: 1.
The exact rational coefficient receipt uses common integer denominators only within each s-degree.
-/
namespace AdS4CFT3.MellinOddRRAllOddDoubleTGroup0Degree0
open Finset
noncomputable section
def numerator : ℕ→ℤ
  | 0=>(-5103:ℤ) + (-3402:ℤ) + (-2835:ℤ) + (-486:ℤ) + (-1134:ℤ) + (-4050:ℤ) + (-17010:ℤ)
  | 1=>(250047:ℤ) + (215901:ℤ) + (125055:ℤ) + (68562:ℤ) + (55566:ℤ) + (216765:ℤ) + (931896:ℤ)
  | 2=>(-43092:ℤ) + (-73797:ℤ) + (-15330:ℤ) + (-27249:ℤ) + (-15120:ℤ) + (-45825:ℤ) + (-220413:ℤ)
  | 3=>(111132:ℤ) + (549318:ℤ) + (16590:ℤ) + (287877:ℤ) + (31752:ℤ) + (413250:ℤ) + (1409919:ℤ)
  | 4=>(-15165:ℤ) + (3360:ℤ) + (-8490:ℤ) + (-7275:ℤ) + (-27570:ℤ)
  | 5=>(12999:ℤ) + (-1995:ℤ) + (17424:ℤ) + (3345:ℤ) + (31773:ℤ)
  | 6=>(-66:ℤ) + (-351:ℤ) + (-417:ℤ)
  | 7=>(33:ℤ) + (33:ℤ)
  | _=>0
def denominator : ℕ→ℕ
  | 0=>32
  | 1=>896
  | 2=>256
  | 3=>3584
  | 4=>256
  | 5=>1792
  | 6=>256
  | 7=>512
  | _=>1
def coefficient (k:ℕ):ℚ:=(numerator k:ℚ)/(denominator k:ℚ)
def value (s:ℚ):ℚ:=∑i∈range 8,coefficient i*s^i

theorem coeff0:coefficient 0=(-8505:ℚ)/8:=by norm_num [coefficient,numerator,denominator]
theorem coeff1:coefficient 1=(16641:ℚ)/8:=by norm_num [coefficient,numerator,denominator]
theorem coeff2:coefficient 2=(-220413:ℚ)/128:=by norm_num [coefficient,numerator,denominator]
theorem coeff3:coefficient 3=(201417:ℚ)/256:=by norm_num [coefficient,numerator,denominator]
theorem coeff4:coefficient 4=(-13785:ℚ)/64:=by norm_num [coefficient,numerator,denominator]
theorem coeff5:coefficient 5=(4539:ℚ)/128:=by norm_num [coefficient,numerator,denominator]
theorem coeff6:coefficient 6=(-417:ℚ)/128:=by norm_num [coefficient,numerator,denominator]
theorem coeff7:coefficient 7=(33:ℚ)/256:=by norm_num [coefficient,numerator,denominator]

theorem actual (s:ℚ):value s=((33:ℚ)/256)*s^7+((-417:ℚ)/128)*s^6+((4539:ℚ)/128)*s^5+((-13785:ℚ)/64)*s^4+((201417:ℚ)/256)*s^3+((-220413:ℚ)/128)*s^2+((16641:ℚ)/8)*s+((-8505:ℚ)/8):=by
  unfold value
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  rw [coeff0,coeff1,coeff2,coeff3,coeff4,coeff5,coeff6,coeff7]
  ring
#print axioms actual
end
end AdS4CFT3.MellinOddRRAllOddDoubleTGroup0Degree0
