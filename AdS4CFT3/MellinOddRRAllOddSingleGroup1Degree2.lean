import AdS4CFT3.MellinOddKKCompositionQuadrature
/-!
# Literal all-odd RR source Single, denominator group 1, t-degree 2
ACR 2207.11138v3 public 3dnotebook2.nb SHA256 ee2c73fcd4309124681b68c563cff36afa82d814fe5c5d28403bbb2a0efdf661.
Every nonzero bivariate source monomial is retained by original source index.
Its monic s-denominator is: (s - 8)*(s - 6)*(s - 4)*(s - 2)**2*(s + 2)**2.
The exact rational coefficient receipt uses common integer denominators only within each s-degree.
-/
namespace AdS4CFT3.MellinOddRRAllOddSingleGroup1Degree2
open Finset
noncomputable section
def numerator : ℕ→ℤ
  | 0=>(-753376:ℤ) + (1143872:ℤ) + (-753376:ℤ)
  | 1=>(4161424:ℤ) + (-6518720:ℤ) + (4161424:ℤ)
  | 2=>(-392736:ℤ) + (653360:ℤ) + (-392736:ℤ)
  | 3=>(-893680:ℤ) + (1302416:ℤ) + (-893680:ℤ)
  | 4=>(1157718:ℤ) + (-1860316:ℤ) + (1157718:ℤ)
  | 5=>(-102193:ℤ) + (175076:ℤ) + (-102193:ℤ)
  | 6=>(-23537:ℤ) + (35079:ℤ) + (-23537:ℤ)
  | 7=>(121531:ℤ) + (-198794:ℤ) + (121531:ℤ)
  | 8=>(-29787:ℤ) + (49984:ℤ) + (-29787:ℤ)
  | 9=>(1678:ℤ) + (-2864:ℤ) + (1678:ℤ)
  | 10=>(-15:ℤ) + (26:ℤ) + (-15:ℤ)
  | _=>0
def denominator : ℕ→ℕ
  | 0=>35
  | 1=>105
  | 2=>21
  | 3=>105
  | 4=>105
  | 5=>35
  | 6=>35
  | 7=>210
  | 8=>210
  | 9=>105
  | 10=>21
  | _=>1
def coefficient (k:ℕ):ℚ:=(numerator k:ℚ)/(denominator k:ℚ)
def value (s:ℚ):ℚ:=∑i∈range 11,coefficient i*s^i

theorem coeff0:coefficient 0=(-10368:ℚ)/1:=by norm_num [coefficient,numerator,denominator]
theorem coeff1:coefficient 1=(601376:ℚ)/35:=by norm_num [coefficient,numerator,denominator]
theorem coeff2:coefficient 2=(-132112:ℚ)/21:=by norm_num [coefficient,numerator,denominator]
theorem coeff3:coefficient 3=(-161648:ℚ)/35:=by norm_num [coefficient,numerator,denominator]
theorem coeff4:coefficient 4=(91024:ℚ)/21:=by norm_num [coefficient,numerator,denominator]
theorem coeff5:coefficient 5=(-5862:ℚ)/7:=by norm_num [coefficient,numerator,denominator]
theorem coeff6:coefficient 6=(-2399:ℚ)/7:=by norm_num [coefficient,numerator,denominator]
theorem coeff7:coefficient 7=(1054:ℚ)/5:=by norm_num [coefficient,numerator,denominator]
theorem coeff8:coefficient 8=(-137:ℚ)/3:=by norm_num [coefficient,numerator,denominator]
theorem coeff9:coefficient 9=(164:ℚ)/35:=by norm_num [coefficient,numerator,denominator]
theorem coeff10:coefficient 10=(-4:ℚ)/21:=by norm_num [coefficient,numerator,denominator]

theorem actual (s:ℚ):value s=((-4:ℚ)/21)*s^10+((164:ℚ)/35)*s^9+((-137:ℚ)/3)*s^8+((1054:ℚ)/5)*s^7+((-2399:ℚ)/7)*s^6+((-5862:ℚ)/7)*s^5+((91024:ℚ)/21)*s^4+((-161648:ℚ)/35)*s^3+((-132112:ℚ)/21)*s^2+((601376:ℚ)/35)*s+(-10368:ℚ):=by
  unfold value
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  rw [coeff0,coeff1,coeff2,coeff3,coeff4,coeff5,coeff6,coeff7,coeff8,coeff9,coeff10]
  ring
#print axioms actual
end
end AdS4CFT3.MellinOddRRAllOddSingleGroup1Degree2
