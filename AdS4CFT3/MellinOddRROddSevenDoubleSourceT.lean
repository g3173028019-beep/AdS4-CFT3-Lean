import Mathlib
/-!
Exact ACR RRfinal [0040] odd double-pole residue s=7; public 3dnotebook2.nb SHA256 ee2c73fcd4309124681b68c563cff36afa82d814fe5c5d28403bbb2a0efdf661.
Both s-pole orders, original outer one-half and common Gamma/remaining propagator stripped.
Every original rational monomial is included in its degree group
with one exact common integer denominator; the accompanying TSV
gives the original term index, ratio and scaled numerator.
-/
namespace AdS4CFT3.MellinOddRROddSevenDoubleSourceT
open Finset
noncomputable section
def sourceNumerators : ℕ→List ℤ
  | 0=>[66906,-169911,197505,-25299,8694,-72225,5670]
  | 1=>[-5261004,15427524,-15830045,1896,-568946,6065200,-165375]
  | 2=>[34891290,-128784705,109447345,28332771,-906626,-44170775,-1190700]
  | 3=>[2462607,-4596417,5564125,-1789902,1825012,-3333125,132300]
  | 4=>[-19051956,47683461,-39378500,-10582734,-10548146,31877875]
  | 5=>[1194732,-153342,187355,828945,1518860,-3576550]
  | 6=>[296919,-1097754,698845,267882,-238742,72850]
  | 7=>[-2961,-1974,1645,282,658,2350]
  | _=>[]

def denominator : ℕ→ℕ
  | 0=>16
  | 1=>1120
  | 2=>26880
  | 3=>8960
  | 4=>107520
  | 5=>71680
  | 6=>107520
  | 7=>7168
  | _=>1

def coefficient (k:ℕ):ℚ:=(sourceNumerators k).sum/denominator k
def source (t:ℚ):ℚ:=∑k∈range 8,coefficient k*t^k

theorem coeff0:coefficient 0=(2835:ℚ)/4:=by norm_num [coefficient,sourceNumerators,denominator]
theorem coeff1:coefficient 1=(-4725:ℚ)/16:=by norm_num [coefficient,sourceNumerators,denominator]
theorem coeff2:coefficient 2=(-2835:ℚ)/32:=by norm_num [coefficient,sourceNumerators,denominator]
theorem coeff3:coefficient 3=(945:ℚ)/32:=by norm_num [coefficient,sourceNumerators,denominator]
theorem coeff4:coefficient 4=(0:ℚ)/1:=by norm_num [coefficient,sourceNumerators,denominator]
theorem coeff5:coefficient 5=(0:ℚ)/1:=by norm_num [coefficient,sourceNumerators,denominator]
theorem coeff6:coefficient 6=(0:ℚ)/1:=by norm_num [coefficient,sourceNumerators,denominator]
theorem coeff7:coefficient 7=(0:ℚ)/1:=by norm_num [coefficient,sourceNumerators,denominator]

theorem actual (t:ℚ):source t=945/32*(t-4)*(t-2)*(t+3):=by
  unfold source
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  rw [coeff0,coeff1,coeff2,coeff3,coeff4,coeff5,coeff6,coeff7]
  <;> ring
#print axioms actual
end
end AdS4CFT3.MellinOddRROddSevenDoubleSourceT
