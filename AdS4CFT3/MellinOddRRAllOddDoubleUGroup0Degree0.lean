import AdS4CFT3.MellinOddKKCompositionQuadrature
/-!
# Literal all-odd RR source DoubleU, denominator group 0, t-degree 0
ACR 2207.11138v3 public 3dnotebook2.nb SHA256 ee2c73fcd4309124681b68c563cff36afa82d814fe5c5d28403bbb2a0efdf661.
Every nonzero bivariate source monomial is retained by original source index.
Its monic s-denominator is: 1.
The exact rational coefficient receipt uses common integer denominators only within each s-degree.
-/
namespace AdS4CFT3.MellinOddRRAllOddDoubleUGroup0Degree0
open Finset
noncomputable section
def numerator : ℕ→ℤ
  | 0=>(-9810:ℤ) + (-119952:ℤ) + (567:ℤ) + (50715:ℤ) + (-900:ℤ) + (-79380:ℤ)
  | 1=>(622080:ℤ) + (3845877:ℤ) + (-28917:ℤ) + (-1008945:ℤ) + (54225:ℤ) + (3484320:ℤ)
  | 2=>(-1328678:ℤ) + (-5550125:ℤ) + (55440:ℤ) + (376460:ℤ) + (-140825:ℤ) + (-42:ℤ) + (-6587770:ℤ)
  | 3=>(1450460:ℤ) + (4718252:ℤ) + (-43617:ℤ) + (686105:ℤ) + (211200:ℤ) + (70:ℤ) + (7022470:ℤ)
  | 4=>(-1370958:ℤ) + (-3891741:ℤ) + (-10899:ℤ) + (-1358455:ℤ) + (-300775:ℤ) + (98:ℤ) + (-6932730:ℤ)
  | 5=>(170050:ℤ) + (461419:ℤ) + (19551:ℤ) + (247485:ℤ) + (63575:ℤ) + (-140:ℤ) + (961940:ℤ)
  | 6=>(-96423:ℤ) + (-326130:ℤ) + (-44730:ℤ) + (-194215:ℤ) + (-80950:ℤ) + (728:ℤ) + (-741720:ℤ)
  | 7=>(10:ℤ) + (49:ℤ) + (21:ℤ) + (35:ℤ) + (25:ℤ) + (140:ℤ)
  | 8=>(-6:ℤ) + (-42:ℤ) + (-63:ℤ) + (-35:ℤ) + (-50:ℤ) + (-14:ℤ) + (-210:ℤ)
  | _=>0
def denominator : ℕ→ℕ
  | 0=>32
  | 1=>640
  | 2=>1280
  | 3=>2560
  | 4=>7680
  | 5=>5120
  | 6=>30720
  | 7=>80
  | 8=>3840
  | _=>1
def coefficient (k:ℕ):ℚ:=(numerator k:ℚ)/(denominator k:ℚ)
def value (s:ℚ):ℚ:=∑i∈range 9,coefficient i*s^i

theorem coeff0:coefficient 0=(-19845:ℚ)/4:=by norm_num [coefficient,numerator,denominator]
theorem coeff1:coefficient 1=(21777:ℚ)/2:=by norm_num [coefficient,numerator,denominator]
theorem coeff2:coefficient 2=(-658777:ℚ)/64:=by norm_num [coefficient,numerator,denominator]
theorem coeff3:coefficient 3=(702247:ℚ)/128:=by norm_num [coefficient,numerator,denominator]
theorem coeff4:coefficient 4=(-231091:ℚ)/128:=by norm_num [coefficient,numerator,denominator]
theorem coeff5:coefficient 5=(48097:ℚ)/128:=by norm_num [coefficient,numerator,denominator]
theorem coeff6:coefficient 6=(-6181:ℚ)/128:=by norm_num [coefficient,numerator,denominator]
theorem coeff7:coefficient 7=(7:ℚ)/2:=by norm_num [coefficient,numerator,denominator]
theorem coeff8:coefficient 8=(-7:ℚ)/64:=by norm_num [coefficient,numerator,denominator]

theorem actual (s:ℚ):value s=((-7:ℚ)/64)*s^8+((7:ℚ)/2)*s^7+((-6181:ℚ)/128)*s^6+((48097:ℚ)/128)*s^5+((-231091:ℚ)/128)*s^4+((702247:ℚ)/128)*s^3+((-658777:ℚ)/64)*s^2+((21777:ℚ)/2)*s+((-19845:ℚ)/4):=by
  unfold value
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  rw [coeff0,coeff1,coeff2,coeff3,coeff4,coeff5,coeff6,coeff7,coeff8]
  ring
#print axioms actual
end
end AdS4CFT3.MellinOddRRAllOddDoubleUGroup0Degree0
