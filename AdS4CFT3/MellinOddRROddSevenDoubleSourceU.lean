import Mathlib
/-!
Exact ACR RRfinal [0040] odd double-pole residue s=7; public 3dnotebook2.nb SHA256 ee2c73fcd4309124681b68c563cff36afa82d814fe5c5d28403bbb2a0efdf661.
Both s-pole orders, original outer one-half and common Gamma/remaining propagator stripped.
Every original rational monomial is included in its degree group
with one exact common integer denominator; the accompanying TSV
gives the original term index, ratio and scaled numerator.
-/
namespace AdS4CFT3.MellinOddRROddSevenDoubleSourceU
open Finset
noncomputable section
def sourceNumerator : ℕ→ℤ
  | 0=>(8686395:ℤ) + (-105698880:ℤ) + (14435820:ℤ) + (99450645:ℤ) + (21322500:ℤ) + (-38196480:ℤ)
  | 1=>(-2373381:ℤ) + (94787658:ℤ) + (-210572082:ℤ) + (-150673677:ℤ) + (663929850:ℤ) + (-402507168:ℤ) +
      (-7408800:ℤ)
  | 2=>(-296658921:ℤ) + (1435613340:ℤ) + (-1051662150:ℤ) + (-1642273745:ℤ) + (3261834400:ℤ) + (-1725904124:ℤ) +
      (-19051200:ℤ)
  | 3=>(-28252443:ℤ) + (46405632:ℤ) + (-44403597:ℤ) + (-85727250:ℤ) + (281590500:ℤ) + (-170142042:ℤ) +
      (-529200:ℤ)
  | 4=>(837921:ℤ) + (-19737624:ℤ) + (10320804:ℤ) + (7837775:ℤ) + (25392500:ℤ) + (-24651376:ℤ)
  | 5=>(1852659:ℤ) + (-9288846:ℤ) + (7964586:ℤ) + (5089735:ℤ) + (9250:ℤ) + (-5627384:ℤ)
  | 6=>(89526:ℤ) + (-237972:ℤ) + (614817:ℤ) + (90335:ℤ) + (-333700:ℤ) + (-223006:ℤ)
  | 7=>(-282:ℤ) + (1974:ℤ) + (2961:ℤ) + (-1645:ℤ) + (-2350:ℤ) + (-658:ℤ)
  | _=>0

def denominator : ℕ→ℕ
  | 0=>2048
  | 1=>14336
  | 2=>107520
  | 3=>35840
  | 4=>30720
  | 5=>71680
  | 6=>53760
  | 7=>7168
  | _=>1

def coefficient (k:ℕ):ℚ:=(sourceNumerator k:ℚ)/(denominator k:ℚ)
def source (t:ℚ):ℚ:=∑k∈range 8,coefficient k*t^k

theorem coeff0:coefficient 0=(0:ℚ)/1:=by norm_num [coefficient,sourceNumerator,denominator]
theorem coeff1:coefficient 1=(-33075:ℚ)/32:=by norm_num [coefficient,sourceNumerator,denominator]
theorem coeff2:coefficient 2=(-2835:ℚ)/8:=by norm_num [coefficient,sourceNumerator,denominator]
theorem coeff3:coefficient 3=(-945:ℚ)/32:=by norm_num [coefficient,sourceNumerator,denominator]
theorem coeff4:coefficient 4=(0:ℚ)/1:=by norm_num [coefficient,sourceNumerator,denominator]
theorem coeff5:coefficient 5=(0:ℚ)/1:=by norm_num [coefficient,sourceNumerator,denominator]
theorem coeff6:coefficient 6=(0:ℚ)/1:=by norm_num [coefficient,sourceNumerator,denominator]
theorem coeff7:coefficient 7=(0:ℚ)/1:=by norm_num [coefficient,sourceNumerator,denominator]

theorem actual (t:ℚ):source t=-945/32*t*(t+5)*(t+7):=by
  unfold source
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  rw [coeff0,coeff1,coeff2,coeff3,coeff4,coeff5,coeff6,coeff7]
  <;> ring
#print axioms actual
end
end AdS4CFT3.MellinOddRROddSevenDoubleSourceU
