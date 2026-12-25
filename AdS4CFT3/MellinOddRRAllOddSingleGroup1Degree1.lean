import AdS4CFT3.MellinOddKKCompositionQuadrature
/-!
# Literal all-odd RR source Single, denominator group 1, t-degree 1
ACR 2207.11138v3 public 3dnotebook2.nb SHA256 ee2c73fcd4309124681b68c563cff36afa82d814fe5c5d28403bbb2a0efdf661.
Every nonzero bivariate source monomial is retained by original source index.
Its monic s-denominator is: (s - 8)*(s - 6)*(s - 4)*(s - 2)**2*(s + 2)**2.
The exact rational coefficient receipt uses common integer denominators only within each s-degree.
-/
namespace AdS4CFT3.MellinOddRRAllOddSingleGroup1Degree1
open Finset
noncomputable section
def numerator : ℕ→ℤ
  | 0=>(3013504:ℤ) + (-4575488:ℤ) + (3013504:ℤ)
  | 1=>(-19419616:ℤ) + (29506496:ℤ) + (-18392032:ℤ)
  | 2=>(13005328:ℤ) + (-19585920:ℤ) + (11026960:ℤ)
  | 3=>(1084528:ℤ) + (-1942864:ℤ) + (2137552:ℤ)
  | 4=>(-5691712:ℤ) + (8743680:ℤ) + (-5357392:ℤ)
  | 5=>(2667330:ℤ) + (-3961228:ℤ) + (2100738:ℤ)
  | 6=>(-38873:ℤ) + (34760:ℤ) + (22783:ℤ)
  | 7=>(-324968:ℤ) + (502825:ℤ) + (-302378:ℤ)
  | 8=>(136100:ℤ) + (-199365:ℤ) + (104579:ℤ)
  | 9=>(-26134:ℤ) + (36448:ℤ) + (-17077:ℤ)
  | 10=>(2566:ℤ) + (-3384:ℤ) + (1390:ℤ)
  | 11=>(-21:ℤ) + (26:ℤ) + (-9:ℤ)
  | _=>0
def denominator : ℕ→ℕ
  | 0=>35
  | 1=>105
  | 2=>105
  | 3=>105
  | 4=>105
  | 5=>105
  | 6=>35
  | 7=>105
  | 8=>105
  | 9=>105
  | 10=>105
  | 11=>21
  | _=>1
def coefficient (k:ℕ):ℚ:=(numerator k:ℚ)/(denominator k:ℚ)
def value (s:ℚ):ℚ:=∑i∈range 12,coefficient i*s^i

theorem coeff0:coefficient 0=(41472:ℚ)/1:=by norm_num [coefficient,numerator,denominator]
theorem coeff1:coefficient 1=(-2768384:ℚ)/35:=by norm_num [coefficient,numerator,denominator]
theorem coeff2:coefficient 2=(4446368:ℚ)/105:=by norm_num [coefficient,numerator,denominator]
theorem coeff3:coefficient 3=(1279216:ℚ)/105:=by norm_num [coefficient,numerator,denominator]
theorem coeff4:coefficient 4=(-2305424:ℚ)/105:=by norm_num [coefficient,numerator,denominator]
theorem coeff5:coefficient 5=(161368:ℚ)/21:=by norm_num [coefficient,numerator,denominator]
theorem coeff6:coefficient 6=(3734:ℚ)/7:=by norm_num [coefficient,numerator,denominator]
theorem coeff7:coefficient 7=(-41507:ℚ)/35:=by norm_num [coefficient,numerator,denominator]
theorem coeff8:coefficient 8=(5902:ℚ)/15:=by norm_num [coefficient,numerator,denominator]
theorem coeff9:coefficient 9=(-6763:ℚ)/105:=by norm_num [coefficient,numerator,denominator]
theorem coeff10:coefficient 10=(572:ℚ)/105:=by norm_num [coefficient,numerator,denominator]
theorem coeff11:coefficient 11=(-4:ℚ)/21:=by norm_num [coefficient,numerator,denominator]

theorem actual (s:ℚ):value s=((-4:ℚ)/21)*s^11+((572:ℚ)/105)*s^10+((-6763:ℚ)/105)*s^9+((5902:ℚ)/15)*s^8+((-41507:ℚ)/35)*s^7+((3734:ℚ)/7)*s^6+((161368:ℚ)/21)*s^5+((-2305424:ℚ)/105)*s^4+((1279216:ℚ)/105)*s^3+((4446368:ℚ)/105)*s^2+((-2768384:ℚ)/35)*s+(41472:ℚ):=by
  unfold value
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  rw [coeff0,coeff1,coeff2,coeff3,coeff4,coeff5,coeff6,coeff7,coeff8,coeff9,coeff10,coeff11]
  ring
#print axioms actual
end
end AdS4CFT3.MellinOddRRAllOddSingleGroup1Degree1
