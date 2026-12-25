import AdS4CFT3.MellinOddKKCompositionQuadrature
/-!
Literal ACR RRfinal [0040] double-pole residue at s=5; full direct s-pole contribution in the other u channel, including both original m,n orders. The polynomial coefficient vanishes exactly.
Every original rational monomial is included in its degree group
with one exact common integer denominator; the accompanying TSV
gives the original term index, ratio and scaled numerator.
-/
namespace AdS4CFT3.MellinOddRROddFiveDoubleSoftU
open Finset
noncomputable section
def sourceNumerator : ℕ→ℤ
  | 0=>(3603195:ℤ) + (-18641196:ℤ) + (2333016:ℤ) + (14119665:ℤ) + (897000:ℤ) + (-2311680:ℤ)
  | 1=>(24721065:ℤ) + (-191452842:ℤ) + (-29911518:ℤ) + (71412705:ℤ) + (278214750:ℤ) + (-152984160:ℤ)
  | 2=>(-32799225:ℤ) + (85920177:ℤ) + (-48773592:ℤ) + (-115816855:ℤ) + (198202925:ℤ) + (-86733430:ℤ)
  | 3=>(-22706862:ℤ) + (44550114:ℤ) + (-25482429:ℤ) + (-72423995:ℤ) + (145085650:ℤ) + (-69022478:ℤ)
  | 4=>(379605:ℤ) + (-5262600:ℤ) + (1677060:ℤ) + (700315:ℤ) + (8812900:ℤ) + (-6307280:ℤ)
  | 5=>(1872285:ℤ) + (-8194074:ℤ) + (5396454:ℤ) + (4190585:ℤ) + (899750:ℤ) + (-4165000:ℤ)
  | 6=>(31470:ℤ) + (-87612:ℤ) + (200277:ℤ) + (36155:ℤ) + (-106300:ℤ) + (-73990:ℤ)
  | 7=>(-1878:ℤ) + (13146:ℤ) + (19719:ℤ) + (-10955:ℤ) + (-15650:ℤ) + (-4382:ℤ)
  | _=>0

def denominator : ℕ→ℕ
  | 0=>2048
  | 1=>71680
  | 2=>53760
  | 3=>107520
  | 4=>43008
  | 5=>215040
  | 6=>53760
  | 7=>107520
  | _=>1

def coefficient (k:ℕ):ℚ:=(sourceNumerator k:ℚ)/(denominator k:ℚ)
def source (t:ℚ):ℚ:=∑k∈range 8,coefficient k*t^k

theorem coeff0:coefficient 0=(0:ℚ)/1:=by norm_num [coefficient,sourceNumerator,denominator]
theorem coeff1:coefficient 1=(0:ℚ)/1:=by norm_num [coefficient,sourceNumerator,denominator]
theorem coeff2:coefficient 2=(0:ℚ)/1:=by norm_num [coefficient,sourceNumerator,denominator]
theorem coeff3:coefficient 3=(0:ℚ)/1:=by norm_num [coefficient,sourceNumerator,denominator]
theorem coeff4:coefficient 4=(0:ℚ)/1:=by norm_num [coefficient,sourceNumerator,denominator]
theorem coeff5:coefficient 5=(0:ℚ)/1:=by norm_num [coefficient,sourceNumerator,denominator]
theorem coeff6:coefficient 6=(0:ℚ)/1:=by norm_num [coefficient,sourceNumerator,denominator]
theorem coeff7:coefficient 7=(0:ℚ)/1:=by norm_num [coefficient,sourceNumerator,denominator]

theorem actual (t:ℚ):source t=0:=by
  unfold source
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  rw [coeff0,coeff1,coeff2,coeff3,coeff4,coeff5,coeff6,coeff7]
  <;> ring
#print axioms actual
end
end AdS4CFT3.MellinOddRROddFiveDoubleSoftU
