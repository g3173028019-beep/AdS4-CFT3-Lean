import Mathlib.Tactic
/-!
# Independent eleven-channel τ23 optical arithmetic

These exact rational strengths are from the candidate tree primaries
and the independently normalized R⁴ and free coefficients. The
loop number was separately obtained by the alternating ACR quartic
projection, not summing the eleven values here. This module checks
only the arithmetic and charge support. The original-source
amputation and optical input normalization are separately identified.
-/
namespace AdS4CFT3.MellinOddKKTwentyThreeCandidateMeasure
open Finset
def mass:ℕ→ℚ
  | 0=>5463230851737809676736835625/458462593024
  | 1=>899687299846438505313801264375/6429568139264
  | 2=>863674852183996446583960595625/1196198723584
  | 3=>773847748269183011116649653125/313637470208
  | 4=>9083580804798496648350081508125/1390176894976
  | 5=>2517343689113332485244653189375/173772111872
  | 6=>118846543734845200861322360625/4238344192
  | 7=>4774906882643098961486244375/98566144
  | 8=>59243797703943611114728246875/788529152
  | 9=>430618047866968235617468125/4194304
  | 10=>1870659141107439844639603125/16777216
  | _=>0

def originalLoop:ℚ:=37080049608757626633676800000/95041567

theorem total:∑b∈range 11,mass b=originalLoop:=by decide +kernel

theorem positive:∀b:Fin 11,0<mass b.val:=by decide +kernel

def charge (b:ℕ):ℚ:=(2*(b:ℚ)+4)/24
def share (b:ℕ):ℚ:=mass b/originalLoop

theorem normalized:∑b∈range 11,share b=1:=by
  have nz:originalLoop≠0:=by norm_num [originalLoop]
  simp only [share,←sum_div,total,div_self nz]

theorem detector (f:ℚ→ℚ):∑b∈range 11,mass b*f (charge b)=
    originalLoop*(∑b∈range 11,share b*f (charge b)):=by
  have nz:originalLoop≠0:=by norm_num [originalLoop]
  rw [mul_sum];apply sum_congr rfl;intro b _
  unfold share;field_simp

#print axioms total
#print axioms normalized
end AdS4CFT3.MellinOddKKTwentyThreeCandidateMeasure
