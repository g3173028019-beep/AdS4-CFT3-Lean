import AdS4CFT3.MellinOddKKCompositionQuadrature
/-!
# Literal all-odd RR source DoubleT, denominator group 0, t-degree 2
ACR 2207.11138v3 public 3dnotebook2.nb SHA256 ee2c73fcd4309124681b68c563cff36afa82d814fe5c5d28403bbb2a0efdf661.
Every nonzero bivariate source monomial is retained by original source index.
Its monic s-denominator is: 1.
The exact rational coefficient receipt uses common integer denominators only within each s-degree.
-/
namespace AdS4CFT3.MellinOddRRAllOddDoubleTGroup0Degree2
open Finset
noncomputable section
def numerator : ℕ→ℤ
  | 0=>(-3067281:ℤ) + (-5338494:ℤ) + (-1137395:ℤ) + (-2103786:ℤ) + (-1028594:ℤ) + (-3200450:ℤ) + (-15876000:ℤ)
  | 1=>(27794151:ℤ) + (61158384:ℤ) + (1719655:ℤ) + (37913328:ℤ) + (10692682:ℤ) + (35408200:ℤ) + (174686400:ℤ)
  | 2=>(-2257290:ℤ) + (-15827385:ℤ) + (4749815:ℤ) + (-10014006:ℤ) + (-2213869:ℤ) + (-7645300:ℤ) + (-33208035:ℤ)
  | 3=>(-997542:ℤ) + (56928732:ℤ) + (-29587285:ℤ) + (46994595:ℤ) + (2108540:ℤ) + (33386300:ℤ) + (108833340:ℤ)
  | 4=>(40047:ℤ) + (-767942:ℤ) + (464940:ℤ) + (-1404275:ℤ) + (-497100:ℤ) + (-2164330:ℤ)
  | 5=>(24556:ℤ) + (-16835:ℤ) + (212935:ℤ) + (20060:ℤ) + (240716:ℤ)
  | 6=>(4:ℤ) + (-165:ℤ) + (-161:ℤ)
  | 7=>(5:ℤ) + (5:ℤ)
  | _=>0
def denominator : ℕ→ℕ
  | 0=>17920
  | 1=>107520
  | 2=>26880
  | 3=>215040
  | 4=>17920
  | 5=>14336
  | 6=>128
  | 7=>128
  | _=>1
def coefficient (k:ℕ):ℚ:=(numerator k:ℚ)/(denominator k:ℚ)
def value (s:ℚ):ℚ:=∑i∈range 8,coefficient i*s^i

theorem coeff0:coefficient 0=(-14175:ℚ)/8:=by norm_num [coefficient,numerator,denominator]
theorem coeff1:coefficient 1=(25995:ℚ)/8:=by norm_num [coefficient,numerator,denominator]
theorem coeff2:coefficient 2=(-316267:ℚ)/128:=by norm_num [coefficient,numerator,denominator]
theorem coeff3:coefficient 3=(259127:ℚ)/256:=by norm_num [coefficient,numerator,denominator]
theorem coeff4:coefficient 4=(-30919:ℚ)/128:=by norm_num [coefficient,numerator,denominator]
theorem coeff5:coefficient 5=(8597:ℚ)/256:=by norm_num [coefficient,numerator,denominator]
theorem coeff6:coefficient 6=(-161:ℚ)/64:=by norm_num [coefficient,numerator,denominator]
theorem coeff7:coefficient 7=(5:ℚ)/64:=by norm_num [coefficient,numerator,denominator]

theorem actual (s:ℚ):value s=((5:ℚ)/64)*s^7+((-161:ℚ)/64)*s^6+((8597:ℚ)/256)*s^5+((-30919:ℚ)/128)*s^4+((259127:ℚ)/256)*s^3+((-316267:ℚ)/128)*s^2+((25995:ℚ)/8)*s+((-14175:ℚ)/8):=by
  unfold value
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  rw [coeff0,coeff1,coeff2,coeff3,coeff4,coeff5,coeff6,coeff7]
  ring
#print axioms actual
end
end AdS4CFT3.MellinOddRRAllOddDoubleTGroup0Degree2
