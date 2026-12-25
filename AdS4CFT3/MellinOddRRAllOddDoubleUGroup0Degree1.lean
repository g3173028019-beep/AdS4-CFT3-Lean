import AdS4CFT3.MellinOddKKCompositionQuadrature
/-!
# Literal all-odd RR source DoubleU, denominator group 0, t-degree 1
ACR 2207.11138v3 public 3dnotebook2.nb SHA256 ee2c73fcd4309124681b68c563cff36afa82d814fe5c5d28403bbb2a0efdf661.
Every nonzero bivariate source monomial is retained by original source index.
Its monic s-denominator is: 1.
The exact rational coefficient receipt uses common integer denominators only within each s-degree.
-/
namespace AdS4CFT3.MellinOddRRAllOddDoubleUGroup0Degree1
open Finset
noncomputable section
def numerator : ℕ→ℤ
  | 0=>(2597430:ℤ) + (7565208:ℤ) + (-214893:ℤ) + (-11257995:ℤ) + (318000:ℤ) + (-992250:ℤ)
  | 1=>(-20884012:ℤ) + (-34089566:ℤ) + (1850121:ℤ) + (70671475:ℤ) + (-3036850:ℤ) + (-1218:ℤ) + (14509950:ℤ)
  | 2=>(4708118:ℤ) + (2776824:ℤ) + (-470529:ℤ) + (-13550645:ℤ) + (888200:ℤ) + (402:ℤ) + (-5647630:ℤ)
  | 3=>(-6327674:ℤ) + (2421671:ℤ) + (768999:ℤ) + (18889605:ℤ) + (-1731825:ℤ) + (1344:ℤ) + (14022120:ℤ)
  | 4=>(14328093:ℤ) + (-29811558:ℤ) + (-2537892:ℤ) + (-58549085:ℤ) + (6546250:ℤ) + (-28028:ℤ) + (-70052220:ℤ)
  | 5=>(-577359:ℤ) + (8311590:ℤ) + (595350:ℤ) + (10533985:ℤ) + (-1073150:ℤ) + (23464:ℤ) + (17813880:ℤ)
  | 6=>(-178659:ℤ) + (-1224594:ℤ) + (-139986:ℤ) + (-1169315:ℤ) + (-16550:ℤ) + (-56:ℤ) + (-2729160:ℤ)
  | 7=>(1188:ℤ) + (5607:ℤ) + (1638:ℤ) + (3920:ℤ) + (2375:ℤ) + (-238:ℤ) + (14490:ℤ)
  | 8=>(-6:ℤ) + (-42:ℤ) + (-63:ℤ) + (-35:ℤ) + (-50:ℤ) + (-14:ℤ) + (-210:ℤ)
  | _=>0
def denominator : ℕ→ℕ
  | 0=>4480
  | 1=>17920
  | 2=>5120
  | 3=>17920
  | 4=>215040
  | 5=>215040
  | 6=>215040
  | 7=>13440
  | 8=>5376
  | _=>1
def coefficient (k:ℕ):ℚ:=(numerator k:ℚ)/(denominator k:ℚ)
def value (s:ℚ):ℚ:=∑i∈range 9,coefficient i*s^i

theorem coeff0:coefficient 0=(-14175:ℚ)/32:=by norm_num [coefficient,numerator,denominator]
theorem coeff1:coefficient 1=(207285:ℚ)/128:=by norm_num [coefficient,numerator,denominator]
theorem coeff2:coefficient 2=(-564763:ℚ)/256:=by norm_num [coefficient,numerator,denominator]
theorem coeff3:coefficient 3=(50079:ℚ)/32:=by norm_num [coefficient,numerator,denominator]
theorem coeff4:coefficient 4=(-166791:ℚ)/256:=by norm_num [coefficient,numerator,denominator]
theorem coeff5:coefficient 5=(21207:ℚ)/128:=by norm_num [coefficient,numerator,denominator]
theorem coeff6:coefficient 6=(-3249:ℚ)/128:=by norm_num [coefficient,numerator,denominator]
theorem coeff7:coefficient 7=(69:ℚ)/32:=by norm_num [coefficient,numerator,denominator]
theorem coeff8:coefficient 8=(-5:ℚ)/64:=by norm_num [coefficient,numerator,denominator]

theorem actual (s:ℚ):value s=((-5:ℚ)/64)*s^8+((69:ℚ)/32)*s^7+((-3249:ℚ)/128)*s^6+((21207:ℚ)/128)*s^5+((-166791:ℚ)/256)*s^4+((50079:ℚ)/32)*s^3+((-564763:ℚ)/256)*s^2+((207285:ℚ)/128)*s+((-14175:ℚ)/32):=by
  unfold value
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  rw [coeff0,coeff1,coeff2,coeff3,coeff4,coeff5,coeff6,coeff7,coeff8]
  ring
#print axioms actual
end
end AdS4CFT3.MellinOddRRAllOddDoubleUGroup0Degree1
