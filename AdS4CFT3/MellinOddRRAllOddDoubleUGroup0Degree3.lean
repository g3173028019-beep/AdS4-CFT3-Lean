import AdS4CFT3.MellinOddKKCompositionQuadrature
/-!
# Literal all-odd RR source DoubleU, denominator group 0, t-degree 3
ACR 2207.11138v3 public 3dnotebook2.nb SHA256 ee2c73fcd4309124681b68c563cff36afa82d814fe5c5d28403bbb2a0efdf661.
Every nonzero bivariate source monomial is retained by original source index.
Its monic s-denominator is: 1.
The exact rational coefficient receipt uses common integer denominators only within each s-degree.
-/
namespace AdS4CFT3.MellinOddRRAllOddDoubleUGroup0Degree3
open Finset
noncomputable section
def numerator : ℕ→ℤ
  | 0=>(2070066:ℤ) + (-3692262:ℤ) + (-1100043:ℤ) + (-2918965:ℤ) + (877550:ℤ) + (854:ℤ) + (-4762800:ℤ)
  | 1=>(-7829697:ℤ) + (14294280:ℤ) + (6254640:ℤ) + (14335405:ℤ) + (-3386900:ℤ) + (11452:ℤ) + (23679180:ℤ)
  | 2=>(6671109:ℤ) + (-13396110:ℤ) + (-10557540:ℤ) + (-16639805:ℤ) + (2340250:ℤ) + (-46004:ℤ) + (-31628100:ℤ)
  | 3=>(-979269:ℤ) + (2902830:ℤ) + (5080950:ℤ) + (3263855:ℤ) + (639650:ℤ) + (41384:ℤ) + (10949400:ℤ)
  | 4=>(-25325:ℤ) + (34776:ℤ) + (-246771:ℤ) + (2170:ℤ) + (-109250:ℤ) + (-2450:ℤ) + (-346850:ℤ)
  | 5=>(8685:ℤ) + (-25704:ℤ) + (51534:ℤ) + (-37415:ℤ) + (54700:ℤ) + (-140:ℤ) + (51660:ℤ)
  | 6=>(-20:ℤ) + (70:ℤ) + (-105:ℤ) + (105:ℤ) + (-50:ℤ) + (-70:ℤ) + (-70:ℤ)
  | _=>0
def denominator : ℕ→ℕ
  | 0=>35840
  | 1=>107520
  | 2=>215040
  | 3=>215040
  | 4=>35840
  | 5=>53760
  | 6=>1792
  | _=>1
def coefficient (k:ℕ):ℚ:=(numerator k:ℚ)/(denominator k:ℚ)
def value (s:ℚ):ℚ:=∑i∈range 7,coefficient i*s^i

theorem coeff0:coefficient 0=(-8505:ℚ)/32:=by norm_num [coefficient,numerator,denominator]
theorem coeff1:coefficient 1=(56379:ℚ)/128:=by norm_num [coefficient,numerator,denominator]
theorem coeff2:coefficient 2=(-75305:ℚ)/256:=by norm_num [coefficient,numerator,denominator]
theorem coeff3:coefficient 3=(13035:ℚ)/128:=by norm_num [coefficient,numerator,denominator]
theorem coeff4:coefficient 4=(-4955:ℚ)/256:=by norm_num [coefficient,numerator,denominator]
theorem coeff5:coefficient 5=(123:ℚ)/64:=by norm_num [coefficient,numerator,denominator]
theorem coeff6:coefficient 6=(-5:ℚ)/64:=by norm_num [coefficient,numerator,denominator]

theorem actual (s:ℚ):value s=((-5:ℚ)/64)*s^6+((123:ℚ)/64)*s^5+((-4955:ℚ)/256)*s^4+((13035:ℚ)/128)*s^3+((-75305:ℚ)/256)*s^2+((56379:ℚ)/128)*s+((-8505:ℚ)/32):=by
  unfold value
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  rw [coeff0,coeff1,coeff2,coeff3,coeff4,coeff5,coeff6]
  ring
#print axioms actual
end
end AdS4CFT3.MellinOddRRAllOddDoubleUGroup0Degree3
