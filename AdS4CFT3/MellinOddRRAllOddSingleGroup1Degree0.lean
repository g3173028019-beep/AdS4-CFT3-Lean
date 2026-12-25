import AdS4CFT3.MellinOddKKCompositionQuadrature
/-!
# Literal all-odd RR source Single, denominator group 1, t-degree 0
ACR 2207.11138v3 public 3dnotebook2.nb SHA256 ee2c73fcd4309124681b68c563cff36afa82d814fe5c5d28403bbb2a0efdf661.
Every nonzero bivariate source monomial is retained by original source index.
Its monic s-denominator is: (s - 8)*(s - 6)*(s - 4)*(s - 2)**2*(s + 2)**2.
The exact rational coefficient receipt uses common integer denominators only within each s-degree.
-/
namespace AdS4CFT3.MellinOddRRAllOddSingleGroup1Degree0
open Finset
noncomputable section
def numerator : ℕ→ℤ
  | 0=>(-8509952:ℤ) + (-10075136:ℤ) + (-8509952:ℤ)
  | 1=>(59644064:ℤ) + (50329184:ℤ) + (57588896:ℤ)
  | 2=>(-15947888:ℤ) + (-5194088:ℤ) + (-14457712:ℤ)
  | 3=>(5259806:ℤ) + (-18683232:ℤ) + (2164574:ℤ)
  | 4=>(16040497:ℤ) + (14850126:ℤ) + (15898369:ℤ)
  | 5=>(-10892067:ℤ) + (-1169050:ℤ) + (-9591723:ℤ)
  | 6=>(4254195:ℤ) + (-4741741:ℤ) + (2947731:ℤ)
  | 7=>(6128879:ℤ) + (7333256:ℤ) + (6507311:ℤ)
  | 8=>(-3111909:ℤ) + (-179690:ℤ) + (-2715445:ℤ)
  | 9=>(1324373:ℤ) + (-435372:ℤ) + (1053377:ℤ)
  | 10=>(-409357:ℤ) + (235110:ℤ) + (-299269:ℤ)
  | 11=>(8511:ℤ) + (-6350:ℤ) + (5679:ℤ)
  | 12=>(-15:ℤ) + (13:ℤ) + (-9:ℤ)
  | _=>0
def denominator : ℕ→ℕ
  | 0=>35
  | 1=>105
  | 2=>35
  | 3=>105
  | 4=>105
  | 5=>105
  | 6=>210
  | 7=>840
  | 8=>560
  | 9=>840
  | 10=>1680
  | 11=>420
  | 12=>21
  | _=>1
def coefficient (k:ℕ):ℚ:=(numerator k:ℚ)/(denominator k:ℚ)
def value (s:ℚ):ℚ:=∑i∈range 13,coefficient i*s^i

theorem coeff0:coefficient 0=(-774144:ℚ)/1:=by norm_num [coefficient,numerator,denominator]
theorem coeff1:coefficient 1=(55854048:ℚ)/35:=by norm_num [coefficient,numerator,denominator]
theorem coeff2:coefficient 2=(-35599688:ℚ)/35:=by norm_num [coefficient,numerator,denominator]
theorem coeff3:coefficient 3=(-11258852:ℚ)/105:=by norm_num [coefficient,numerator,denominator]
theorem coeff4:coefficient 4=(46788992:ℚ)/105:=by norm_num [coefficient,numerator,denominator]
theorem coeff5:coefficient 5=(-4330568:ℚ)/21:=by norm_num [coefficient,numerator,denominator]
theorem coeff6:coefficient 6=(70291:ℚ)/6:=by norm_num [coefficient,numerator,denominator]
theorem coeff7:coefficient 7=(475463:ℚ)/20:=by norm_num [coefficient,numerator,denominator]
theorem coeff8:coefficient 8=(-1501761:ℚ)/140:=by norm_num [coefficient,numerator,denominator]
theorem coeff9:coefficient 9=(971189:ℚ)/420:=by norm_num [coefficient,numerator,denominator]
theorem coeff10:coefficient 10=(-118379:ℚ)/420:=by norm_num [coefficient,numerator,denominator]
theorem coeff11:coefficient 11=(56:ℚ)/3:=by norm_num [coefficient,numerator,denominator]
theorem coeff12:coefficient 12=(-11:ℚ)/21:=by norm_num [coefficient,numerator,denominator]

theorem actual (s:ℚ):value s=((-11:ℚ)/21)*s^12+((56:ℚ)/3)*s^11+((-118379:ℚ)/420)*s^10+((971189:ℚ)/420)*s^9+((-1501761:ℚ)/140)*s^8+((475463:ℚ)/20)*s^7+((70291:ℚ)/6)*s^6+((-4330568:ℚ)/21)*s^5+((46788992:ℚ)/105)*s^4+((-11258852:ℚ)/105)*s^3+((-35599688:ℚ)/35)*s^2+((55854048:ℚ)/35)*s+(-774144:ℚ):=by
  unfold value
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  rw [coeff0,coeff1,coeff2,coeff3,coeff4,coeff5,coeff6,coeff7,coeff8,coeff9,coeff10,coeff11,coeff12]
  ring
#print axioms actual
end
end AdS4CFT3.MellinOddRRAllOddSingleGroup1Degree0
