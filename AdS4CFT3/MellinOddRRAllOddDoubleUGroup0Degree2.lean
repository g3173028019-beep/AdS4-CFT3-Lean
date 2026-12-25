import AdS4CFT3.MellinOddKKCompositionQuadrature
/-!
# Literal all-odd RR source DoubleU, denominator group 0, t-degree 2
ACR 2207.11138v3 public 3dnotebook2.nb SHA256 ee2c73fcd4309124681b68c563cff36afa82d814fe5c5d28403bbb2a0efdf661.
Every nonzero bivariate source monomial is retained by original source index.
Its monic s-denominator is: 1.
The exact rational coefficient receipt uses common integer denominators only within each s-degree.
-/
namespace AdS4CFT3.MellinOddRRAllOddDoubleUGroup0Degree2
open Finset
noncomputable section
def numerator : ℕ→ℤ
  | 0=>(-5979030:ℤ) + (403494:ℤ) + (940401:ℤ) + (18488715:ℤ) + (-1152150:ℤ) + (-630:ℤ) + (12700800:ℤ)
  | 1=>(9585461:ℤ) + (-4423937:ℤ) + (-1856778:ℤ) + (-30807875:ℤ) + (2113625:ℤ) + (1344:ℤ) + (-25388160:ℤ)
  | 2=>(-12258403:ℤ) + (13193600:ℤ) + (3322200:ℤ) + (41510595:ℤ) + (-3115200:ℤ) + (5208:ℤ) + (42658000:ℤ)
  | 3=>(11449527:ℤ) + (-22721895:ℤ) + (-5277825:ℤ) + (-45105620:ℤ) + (2959525:ℤ) + (-25592:ℤ) + (-58721880:ℤ)
  | 4=>(-3281811:ℤ) + (12371394:ℤ) + (3882186:ℤ) + (19076225:ℤ) + (-241450:ℤ) + (42896:ℤ) + (31849440:ℤ)
  | 5=>(131199:ℤ) + (-1583652:ℤ) + (-972468:ℤ) + (-2232335:ℤ) + (-451400:ℤ) + (-3584:ℤ) + (-5112240:ℤ)
  | 6=>(-491:ℤ) + (7420:ℤ) + (11340:ℤ) + (6755:ℤ) + (13000:ℤ) + (-504:ℤ) + (37520:ℤ)
  | 7=>(4:ℤ) + (7:ℤ) + (-42:ℤ) + (-25:ℤ) + (-14:ℤ) + (-70:ℤ)
  | _=>0
def denominator : ℕ→ℕ
  | 0=>17920
  | 1=>17920
  | 2=>35840
  | 3=>107520
  | 4=>215040
  | 5=>215040
  | 6=>17920
  | 7=>896
  | _=>1
def coefficient (k:ℕ):ℚ:=(numerator k:ℚ)/(denominator k:ℚ)
def value (s:ℚ):ℚ:=∑i∈range 8,coefficient i*s^i

theorem coeff0:coefficient 0=(2835:ℚ)/2:=by norm_num [coefficient,numerator,denominator]
theorem coeff1:coefficient 1=(-5667:ℚ)/2:=by norm_num [coefficient,numerator,denominator]
theorem coeff2:coefficient 2=(76175:ℚ)/32:=by norm_num [coefficient,numerator,denominator]
theorem coeff3:coefficient 3=(-69907:ℚ)/64:=by norm_num [coefficient,numerator,denominator]
theorem coeff4:coefficient 4=(9479:ℚ)/32:=by norm_num [coefficient,numerator,denominator]
theorem coeff5:coefficient 5=(-3043:ℚ)/64:=by norm_num [coefficient,numerator,denominator]
theorem coeff6:coefficient 6=(67:ℚ)/16:=by norm_num [coefficient,numerator,denominator]
theorem coeff7:coefficient 7=(-5:ℚ)/32:=by norm_num [coefficient,numerator,denominator]

theorem actual (s:ℚ):value s=((-5:ℚ)/32)*s^7+((67:ℚ)/16)*s^6+((-3043:ℚ)/64)*s^5+((9479:ℚ)/32)*s^4+((-69907:ℚ)/64)*s^3+((76175:ℚ)/32)*s^2+((-5667:ℚ)/2)*s+((2835:ℚ)/2):=by
  unfold value
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  rw [coeff0,coeff1,coeff2,coeff3,coeff4,coeff5,coeff6,coeff7]
  ring
#print axioms actual
end
end AdS4CFT3.MellinOddRRAllOddDoubleUGroup0Degree2
