import AdS4CFT3.MellinOddKKCompositionQuadrature
/-!
# Literal all-odd RR source Single, denominator group 0, t-degree 0
ACR 2207.11138v3 public 3dnotebook2.nb SHA256 ee2c73fcd4309124681b68c563cff36afa82d814fe5c5d28403bbb2a0efdf661.
Every nonzero bivariate source monomial is retained by original source index.
Its monic s-denominator is: (s - 8)*(s - 6)*(s - 4)*(s - 2)*(s + 2).
The exact rational coefficient receipt uses common integer denominators only within each s-degree.
-/
namespace AdS4CFT3.MellinOddRRAllOddSingleGroup0Degree0
open Finset
noncomputable section
def numerator : ℕ→ℤ
  | 0=>(-1194272:ℤ) + (2287744:ℤ) + (-1819232:ℤ)
  | 1=>(9883496:ℤ) + (-16469056:ℤ) + (11282456:ℤ)
  | 2=>(-10631818:ℤ) + (15197080:ℤ) + (-8370910:ℤ)
  | 3=>(9927993:ℤ) + (-11188144:ℤ) + (3440975:ℤ)
  | 4=>(-87213:ℤ) + (-3261712:ℤ) + (4793733:ℤ)
  | 5=>(-3079099:ℤ) + (4466816:ℤ) + (-2505037:ℤ)
  | 6=>(3318537:ℤ) + (-4006136:ℤ) + (1557735:ℤ)
  | 7=>(-1340023:ℤ) + (1443092:ℤ) + (-386965:ℤ)
  | 8=>(409981:ℤ) + (-404032:ℤ) + (67099:ℤ)
  | 9=>(-8511:ℤ) + (7808:ℤ) + (-601:ℤ)
  | 10=>(15:ℤ) + (-13:ℤ)
  | _=>0
def denominator : ℕ→ℕ
  | 0=>35
  | 1=>105
  | 2=>105
  | 3=>210
  | 4=>420
  | 5=>280
  | 6=>560
  | 7=>840
  | 8=>1680
  | 9=>420
  | 10=>21
  | _=>1
def coefficient (k:ℕ):ℚ:=(numerator k:ℚ)/(denominator k:ℚ)
def value (s:ℚ):ℚ:=∑i∈range 11,coefficient i*s^i

theorem coeff0:coefficient 0=(-20736:ℚ)/1:=by norm_num [coefficient,numerator,denominator]
theorem coeff1:coefficient 1=(1565632:ℚ)/35:=by norm_num [coefficient,numerator,denominator]
theorem coeff2:coefficient 2=(-543664:ℚ)/15:=by norm_num [coefficient,numerator,denominator]
theorem coeff3:coefficient 3=(1090412:ℚ)/105:=by norm_num [coefficient,numerator,denominator]
theorem coeff4:coefficient 4=(361202:ℚ)/105:=by norm_num [coefficient,numerator,denominator]
theorem coeff5:coefficient 5=(-27933:ℚ)/7:=by norm_num [coefficient,numerator,denominator]
theorem coeff6:coefficient 6=(108767:ℚ)/70:=by norm_num [coefficient,numerator,denominator]
theorem coeff7:coefficient 7=(-11829:ℚ)/35:=by norm_num [coefficient,numerator,denominator]
theorem coeff8:coefficient 8=(9131:ℚ)/210:=by norm_num [coefficient,numerator,denominator]
theorem coeff9:coefficient 9=(-326:ℚ)/105:=by norm_num [coefficient,numerator,denominator]
theorem coeff10:coefficient 10=(2:ℚ)/21:=by norm_num [coefficient,numerator,denominator]

theorem actual (s:ℚ):value s=((2:ℚ)/21)*s^10+((-326:ℚ)/105)*s^9+((9131:ℚ)/210)*s^8+((-11829:ℚ)/35)*s^7+((108767:ℚ)/70)*s^6+((-27933:ℚ)/7)*s^5+((361202:ℚ)/105)*s^4+((1090412:ℚ)/105)*s^3+((-543664:ℚ)/15)*s^2+((1565632:ℚ)/35)*s+(-20736:ℚ):=by
  unfold value
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  rw [coeff0,coeff1,coeff2,coeff3,coeff4,coeff5,coeff6,coeff7,coeff8,coeff9,coeff10]
  ring
#print axioms actual
end
end AdS4CFT3.MellinOddRRAllOddSingleGroup0Degree0
