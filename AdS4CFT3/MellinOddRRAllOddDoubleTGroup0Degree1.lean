import AdS4CFT3.MellinOddKKCompositionQuadrature
/-!
# Literal all-odd RR source DoubleT, denominator group 0, t-degree 1
ACR 2207.11138v3 public 3dnotebook2.nb SHA256 ee2c73fcd4309124681b68c563cff36afa82d814fe5c5d28403bbb2a0efdf661.
Every nonzero bivariate source monomial is retained by original source index.
Its monic s-denominator is: 1.
The exact rational coefficient receipt uses common integer denominators only within each s-degree.
-/
namespace AdS4CFT3.MellinOddRRAllOddDoubleTGroup0Degree1
open Finset
noncomputable section
def numerator : ℕ→ℤ
  | 0=>(1212813:ℤ) + (870912:ℤ) + (523635:ℤ) + (179658:ℤ) + (310632:ℤ) + (1069800:ℤ) + (4167450:ℤ)
  | 1=>(-8078427:ℤ) + (-8278998:ℤ) + (-2986025:ℤ) + (-3156936:ℤ) + (-2172674:ℤ) + (-7917050:ℤ) + (-32590110:ℤ)
  | 2=>(811440:ℤ) + (1915375:ℤ) + (90195:ℤ) + (880654:ℤ) + (388192:ℤ) + (1260485:ℤ) + (5346341:ℤ)
  | 3=>(-955206:ℤ) + (-11677414:ℤ) + (2913715:ℤ) + (-6069181:ℤ) + (-526204:ℤ) + (-7609050:ℤ) + (-23923340:ℤ)
  | 4=>(-28098:ℤ) + (1608663:ℤ) + (-555940:ℤ) + (1326040:ℤ) + (810325:ℤ) + (3160990:ℤ)
  | 5=>(-58450:ℤ) + (13769:ℤ) + (-133929:ℤ) + (-19070:ℤ) + (-197680:ℤ)
  | 6=>(104:ℤ) + (1107:ℤ) + (1211:ℤ)
  | 7=>(-11:ℤ) + (-11:ℤ)
  | _=>0
def denominator : ℕ→ℕ
  | 0=>4480
  | 1=>17920
  | 2=>3584
  | 3=>35840
  | 4=>17920
  | 5=>7168
  | 6=>512
  | 7=>128
  | _=>1
def coefficient (k:ℕ):ℚ:=(numerator k:ℚ)/(denominator k:ℚ)
def value (s:ℚ):ℚ:=∑i∈range 8,coefficient i*s^i

theorem coeff0:coefficient 0=(59535:ℚ)/32:=by norm_num [coefficient,numerator,denominator]
theorem coeff1:coefficient 1=(-465573:ℚ)/128:=by norm_num [coefficient,numerator,denominator]
theorem coeff2:coefficient 2=(763763:ℚ)/256:=by norm_num [coefficient,numerator,denominator]
theorem coeff3:coefficient 3=(-170881:ℚ)/128:=by norm_num [coefficient,numerator,denominator]
theorem coeff4:coefficient 4=(45157:ℚ)/128:=by norm_num [coefficient,numerator,denominator]
theorem coeff5:coefficient 5=(-1765:ℚ)/32:=by norm_num [coefficient,numerator,denominator]
theorem coeff6:coefficient 6=(1211:ℚ)/256:=by norm_num [coefficient,numerator,denominator]
theorem coeff7:coefficient 7=(-11:ℚ)/64:=by norm_num [coefficient,numerator,denominator]

theorem actual (s:ℚ):value s=((-11:ℚ)/64)*s^7+((1211:ℚ)/256)*s^6+((-1765:ℚ)/32)*s^5+((45157:ℚ)/128)*s^4+((-170881:ℚ)/128)*s^3+((763763:ℚ)/256)*s^2+((-465573:ℚ)/128)*s+((59535:ℚ)/32):=by
  unfold value
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  rw [coeff0,coeff1,coeff2,coeff3,coeff4,coeff5,coeff6,coeff7]
  ring
#print axioms actual
end
end AdS4CFT3.MellinOddRRAllOddDoubleTGroup0Degree1
