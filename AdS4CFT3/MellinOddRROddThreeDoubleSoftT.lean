import AdS4CFT3.MellinOddKKCompositionQuadrature
/-!
Literal ACR RRfinal [0040] double-pole residue at s=3; full direct s-pole contribution in the other t channel, including both original m,n orders. The polynomial coefficient vanishes exactly.
Every original rational monomial is included in its degree group
with one exact common integer denominator; the accompanying TSV
gives the original term index, ratio and scaled numerator.
-/
namespace AdS4CFT3.MellinOddRROddThreeDoubleSoftT
open Finset
noncomputable section
def sourceNumerator : ℕ→ℤ
  | 0=>(-8505:ℤ) + (5670:ℤ) + (1944:ℤ) + (-1134:ℤ) + (2025:ℤ)
  | 1=>(244944:ℤ) + (580041:ℤ) + (-17010:ℤ) + (-16524:ℤ) + (636174:ℤ) + (-1427625:ℤ)
  | 2=>(-122472:ℤ) + (287847:ℤ) + (-414540:ℤ) + (-133542:ℤ) + (-301518:ℤ) + (684225:ℤ)
  | 3=>(6804:ℤ) + (42336:ℤ) + (136395:ℤ) + (33237:ℤ) + (268128:ℤ) + (-486900:ℤ)
  | 4=>(20412:ℤ) + (-45927:ℤ) + (18900:ℤ) + (9234:ℤ) + (-27594:ℤ) + (24975:ℤ)
  | 5=>(-74844:ℤ) + (76734:ℤ) + (-38115:ℤ) + (-20601:ℤ) + (41076:ℤ) + (15750:ℤ)
  | 6=>(5103:ℤ) + (-378:ℤ) + (-315:ℤ) + (378:ℤ) + (-1638:ℤ) + (-3150:ℤ)
  | 7=>(-1701:ℤ) + (-1134:ℤ) + (945:ℤ) + (162:ℤ) + (378:ℤ) + (1350:ℤ)
  | _=>0

def denominator : ℕ→ℕ
  | 0=>8
  | 1=>2240
  | 2=>1280
  | 3=>2560
  | 4=>1024
  | 5=>10240
  | 6=>5120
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
end AdS4CFT3.MellinOddRROddThreeDoubleSoftT
