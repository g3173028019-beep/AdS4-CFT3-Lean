import AdS4CFT3.MellinOddKKCompositionQuadrature
/-!
Literal ACR RRfinal [0040] double-pole residue at s=3; full direct s-pole contribution in the other u channel, including both original m,n orders. The polynomial coefficient vanishes exactly.
Every original rational monomial is included in its degree group
with one exact common integer denominator; the accompanying TSV
gives the original term index, ratio and scaled numerator.
-/
namespace AdS4CFT3.MellinOddRROddThreeDoubleSoftU
open Finset
noncomputable section
def sourceNumerator : ℕ→ℤ
  | 0=>(309987:ℤ) + (-1229256:ℤ) + (61236:ℤ) + (911925:ℤ) + (-29700:ℤ) + (-24192:ℤ)
  | 1=>(10795059:ℤ) + (-44134902:ℤ) + (1806462:ℤ) + (31570875:ℤ) + (2651850:ℤ) + (-2689344:ℤ)
  | 2=>(-154575:ℤ) + (402192:ℤ) + (-139482:ℤ) + (-465255:ℤ) + (600300:ℤ) + (-243180:ℤ)
  | 3=>(-156519:ℤ) + (463428:ℤ) + (-141183:ℤ) + (-458640:ℤ) + (451800:ℤ) + (-158886:ℤ)
  | 4=>(459:ℤ) + (-19656:ℤ) + (-6804:ℤ) + (-315:ℤ) + (49500:ℤ) + (-23184:ℤ)
  | 5=>(15093:ℤ) + (-65394:ℤ) + (23814:ℤ) + (36225:ℤ) + (13950:ℤ) + (-23688:ℤ)
  | 6=>(270:ℤ) + (-756:ℤ) + (1701:ℤ) + (315:ℤ) + (-900:ℤ) + (-630:ℤ)
  | 7=>(-162:ℤ) + (1134:ℤ) + (1701:ℤ) + (-945:ℤ) + (-1350:ℤ) + (-378:ℤ)
  | _=>0

def denominator : ℕ→ℕ
  | 0=>2048
  | 1=>71680
  | 2=>5120
  | 3=>5120
  | 4=>2048
  | 5=>10240
  | 6=>2560
  | 7=>35840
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
end AdS4CFT3.MellinOddRROddThreeDoubleSoftU
