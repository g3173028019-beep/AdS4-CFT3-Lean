import AdS4CFT3.MellinOddKKCompositionQuadrature
/-!
# Literal all-odd RR source Single, denominator group 0, t-degree 1
ACR 2207.11138v3 public 3dnotebook2.nb SHA256 ee2c73fcd4309124681b68c563cff36afa82d814fe5c5d28403bbb2a0efdf661.
Every nonzero bivariate source monomial is retained by original source index.
Its monic s-denominator is: (s - 8)*(s - 6)*(s - 4)*(s - 2)*(s + 2).
The exact rational coefficient receipt uses common integer denominators only within each s-degree.
-/
namespace AdS4CFT3.MellinOddRRAllOddSingleGroup0Degree1
open Finset
noncomputable section
def numerator : ℕ→ℤ
  | 0=>(-42064:ℤ) + (-228352:ℤ) + (270416:ℤ)
  | 1=>(-555344:ℤ) + (1490176:ℤ) + (-934832:ℤ)
  | 2=>(1307303:ℤ) + (-1203008:ℤ) + (-104295:ℤ)
  | 3=>(-1744399:ℤ) + (650336:ℤ) + (1094063:ℤ)
  | 4=>(326521:ℤ) + (530784:ℤ) + (-857305:ℤ)
  | 5=>(1338659:ℤ) + (-1091616:ℤ) + (-247043:ℤ)
  | 6=>(-363041:ℤ) + (195768:ℤ) + (167273:ℤ)
  | 7=>(167493:ℤ) + (-74672:ℤ) + (-92821:ℤ)
  | 8=>(-4691:ℤ) + (1888:ℤ) + (2803:ℤ)
  | 9=>(21:ℤ) + (-8:ℤ) + (-13:ℤ)
  | _=>0
def denominator : ℕ→ℕ
  | 0=>35
  | 1=>105
  | 2=>105
  | 3=>210
  | 4=>420
  | 5=>840
  | 6=>420
  | 7=>840
  | 8=>210
  | 9=>21
  | _=>1
def coefficient (k:ℕ):ℚ:=(numerator k:ℚ)/(denominator k:ℚ)
def value (s:ℚ):ℚ:=∑i∈range 10,coefficient i*s^i

theorem coeff0:coefficient 0=(0:ℚ)/1:=by norm_num [coefficient,numerator,denominator]
theorem coeff1:coefficient 1=(0:ℚ)/1:=by norm_num [coefficient,numerator,denominator]
theorem coeff2:coefficient 2=(0:ℚ)/1:=by norm_num [coefficient,numerator,denominator]
theorem coeff3:coefficient 3=(0:ℚ)/1:=by norm_num [coefficient,numerator,denominator]
theorem coeff4:coefficient 4=(0:ℚ)/1:=by norm_num [coefficient,numerator,denominator]
theorem coeff5:coefficient 5=(0:ℚ)/1:=by norm_num [coefficient,numerator,denominator]
theorem coeff6:coefficient 6=(0:ℚ)/1:=by norm_num [coefficient,numerator,denominator]
theorem coeff7:coefficient 7=(0:ℚ)/1:=by norm_num [coefficient,numerator,denominator]
theorem coeff8:coefficient 8=(0:ℚ)/1:=by norm_num [coefficient,numerator,denominator]
theorem coeff9:coefficient 9=(0:ℚ)/1:=by norm_num [coefficient,numerator,denominator]

theorem actual (s:ℚ):value s=0:=by
  unfold value
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  rw [coeff0,coeff1,coeff2,coeff3,coeff4,coeff5,coeff6,coeff7,coeff8,coeff9]
  ring
#print axioms actual
end
end AdS4CFT3.MellinOddRRAllOddSingleGroup0Degree1
