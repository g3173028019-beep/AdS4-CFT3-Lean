import AdS4CFT3.MellinOddKKCompositionQuadrature
/-!
Literal ACR RRfinal [0040] double-pole residue at s=5; full direct s-pole contribution in the other t channel, including both original m,n orders. The polynomial coefficient vanishes exactly.
Every original rational monomial is included in its degree group
with one exact common integer denominator; the accompanying TSV
gives the original term index, ratio and scaled numerator.
-/
namespace AdS4CFT3.MellinOddRROddFiveDoubleSoftT
open Finset
noncomputable section
def sourceNumerator : ℕ→ℤ
  | 0=>(57834:ℤ) + (-341334:ℤ) + (282555:ℤ) + (65043:ℤ) + (-6048:ℤ) + (-58050:ℤ)
  | 1=>(-5686254:ℤ) + (38660454:ℤ) + (-29673105:ℤ) + (-8387649:ℤ) + (3007704:ℤ) + (2078850:ℤ)
  | 2=>(-1444338:ℤ) + (-223587:ℤ) + (-1957935:ℤ) + (-13473:ℤ) + (-3525942:ℤ) + (7165275:ℤ)
  | 3=>(22591674:ℤ) + (-60170334:ℤ) + (60303845:ℤ) + (18466017:ℤ) + (23968448:ℤ) + (-65159650:ℤ)
  | 4=>(-265356:ℤ) + (282681:ℤ) + (-483840:ℤ) + (-181458:ℤ) + (-494802:ℤ) + (1142775:ℤ)
  | 5=>(-1418004:ℤ) + (5539254:ℤ) + (-2862755:ℤ) + (-1038129:ℤ) + (2573284:ℤ) + (-2793650:ℤ)
  | 6=>(87507:ℤ) + (-89082:ℤ) + (49665:ℤ) + (25362:ℤ) + (-39102:ℤ) + (-34350:ℤ)
  | 7=>(-19719:ℤ) + (-13146:ℤ) + (10955:ℤ) + (1878:ℤ) + (4382:ℤ) + (15650:ℤ)
  | _=>0

def denominator : ℕ→ℕ
  | 0=>64
  | 1=>8960
  | 2=>8960
  | 3=>107520
  | 4=>7168
  | 5=>215040
  | 6=>35840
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
end AdS4CFT3.MellinOddRROddFiveDoubleSoftT
