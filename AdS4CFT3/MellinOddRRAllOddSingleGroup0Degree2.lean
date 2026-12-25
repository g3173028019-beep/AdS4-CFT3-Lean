import AdS4CFT3.MellinOddKKCompositionQuadrature
/-!
# Literal all-odd RR source Single, denominator group 0, t-degree 2
ACR 2207.11138v3 public 3dnotebook2.nb SHA256 ee2c73fcd4309124681b68c563cff36afa82d814fe5c5d28403bbb2a0efdf661.
Every nonzero bivariate source monomial is retained by original source index.
Its monic s-denominator is: (s - 8)*(s - 6)*(s - 4)*(s - 2)*(s + 2).
The exact rational coefficient receipt uses common integer denominators only within each s-degree.
-/
namespace AdS4CFT3.MellinOddRRAllOddSingleGroup0Degree2
open Finset
noncomputable section
def numerator : ℕ→ℤ
  | 0=>0
  | 1=>(10704:ℤ) + (-10704:ℤ)
  | 2=>(-17932:ℤ) + (17932:ℤ)
  | 3=>(9162:ℤ) + (-9162:ℤ)
  | 4=>(621:ℤ) + (-621:ℤ)
  | 5=>(-4671:ℤ) + (4671:ℤ)
  | 6=>(1851:ℤ) + (-1851:ℤ)
  | 7=>(-156:ℤ) + (156:ℤ)
  | 8=>(2:ℤ) + (-2:ℤ)
  | _=>0
def denominator : ℕ→ℕ
  | 0=>1
  | 1=>35
  | 2=>35
  | 3=>35
  | 4=>35
  | 5=>70
  | 6=>70
  | 7=>35
  | 8=>7
  | _=>1
def coefficient (k:ℕ):ℚ:=(numerator k:ℚ)/(denominator k:ℚ)
def value (s:ℚ):ℚ:=∑i∈range 9,coefficient i*s^i

theorem coeff0:coefficient 0=(0:ℚ)/1:=by norm_num [coefficient,numerator,denominator]
theorem coeff1:coefficient 1=(0:ℚ)/1:=by norm_num [coefficient,numerator,denominator]
theorem coeff2:coefficient 2=(0:ℚ)/1:=by norm_num [coefficient,numerator,denominator]
theorem coeff3:coefficient 3=(0:ℚ)/1:=by norm_num [coefficient,numerator,denominator]
theorem coeff4:coefficient 4=(0:ℚ)/1:=by norm_num [coefficient,numerator,denominator]
theorem coeff5:coefficient 5=(0:ℚ)/1:=by norm_num [coefficient,numerator,denominator]
theorem coeff6:coefficient 6=(0:ℚ)/1:=by norm_num [coefficient,numerator,denominator]
theorem coeff7:coefficient 7=(0:ℚ)/1:=by norm_num [coefficient,numerator,denominator]
theorem coeff8:coefficient 8=(0:ℚ)/1:=by norm_num [coefficient,numerator,denominator]

theorem actual (s:ℚ):value s=0:=by
  unfold value
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  rw [coeff0,coeff1,coeff2,coeff3,coeff4,coeff5,coeff6,coeff7,coeff8]
  ring
#print axioms actual
end
end AdS4CFT3.MellinOddRRAllOddSingleGroup0Degree2
