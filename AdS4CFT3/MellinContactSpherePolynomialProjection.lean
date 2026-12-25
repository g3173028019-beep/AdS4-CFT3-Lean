import AdS4CFT3.MellinContactSphereHalfMoments
/-!
# Original localization components of the four SUSY polynomial amplitudes

The R-symmetry-constant components come directly from M4,M6,M7,M8
in 3dnotebook2.nb (arXiv:2207.11138v3). The second expansion is
independently obtained from two negative-integer Newton differences.
Removing the two apparent poles is a polynomial *identity*, so no
exception is hidden on an integration line. The four sphere integrals
of ACR 2107.10274 (4.13) are comparisons, not quadrature inputs.
-/
namespace AdS4CFT3.MellinContactSpherePolynomialProjection
open MellinContactSphereHalfMoments (poch basis)
inductive Term | four | six | seven | eight deriving DecidableEq
abbrev Slot := ℕ × ℕ × ℚ
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

def original : Term → List Slot
  | .four => [
    (2,2,1),
    (2,1,-34/7),
    (2,0,40/7),
    (1,3,2),
    (1,2,-90/7),
    (1,1,932/35),
    (1,0,-624/35),
    (0,4,1),
    (0,3,-8),
    (0,2,116/5),
    (0,1,-144/5),
    (0,0,64/5)]
  | .six => [
    (4,2,2),
    (4,1,-108/11),
    (4,0,128/11),
    (3,3,6),
    (3,2,-40),
    (3,1,952/11),
    (3,0,-672/11),
    (2,4,8),
    (2,3,-752/11),
    (2,2,2240/11),
    (2,1,-18528/77),
    (2,0,6592/77),
    (1,5,6),
    (1,4,-684/11),
    (1,3,2544/11),
    (1,2,-2560/7),
    (1,1,15872/77),
    (1,0,256/77),
    (0,6,2),
    (0,5,-24),
    (0,4,1176/11),
    (0,3,-2368/11),
    (0,2,1920/11),
    (0,0,-512/11)]
  | .seven => [
    (4,3,-1),
    (4,2,426/13),
    (4,1,-20368/143),
    (4,0,23136/143),
    (3,4,-3),
    (3,3,1346/13),
    (3,2,-85740/143),
    (3,1,176312/143),
    (3,0,-121248/143),
    (2,5,-3),
    (2,4,1752/13),
    (2,3,-144736/143),
    (2,2,413168/143),
    (2,1,-480496/143),
    (2,0,171584/143),
    (1,6,-1),
    (1,5,90),
    (1,4,-123980/143),
    (1,3,451248/143),
    (1,2,-709520/143),
    (1,1,404544/143),
    (0,6,26),
    (0,5,-312),
    (0,4,15288/11),
    (0,3,-30784/11),
    (0,2,24960/11),
    (0,0,-6656/11)]
  | .eight => [
    (6,2,4),
    (6,1,-296/15),
    (6,0,352/15),
    (5,3,16),
    (5,2,-1624/15),
    (5,1,9296/39),
    (5,0,-33472/195),
    (4,4,32),
    (4,3,-31762376/114075),
    (4,2,422174432/494325),
    (4,1,-1576598368/1482975),
    (4,0,210369152/494325),
    (3,5,40),
    (3,4,-16146776/38025),
    (3,3,2463180016/1482975),
    (3,2,-286143616/98865),
    (3,1,3057765632/1482975),
    (3,0,-52774912/164775),
    (2,6,32),
    (2,5,-15213896/38025),
    (2,4,940184704/494325),
    (2,3,-6291721216/1482975),
    (2,2,6397532288/1482975),
    (2,1,-2127623296/1482975),
    (2,0,-180169216/1482975),
    (1,7,16),
    (1,6,-26165096/114075),
    (1,5,3232624/2535),
    (1,4,-1015974112/296595),
    (1,3,243444224/54925),
    (1,2,-130163840/59319),
    (1,1,-1335808/54925),
    (0,8,4),
    (0,7,-64),
    (0,6,3541552/8775),
    (0,5,-3683008/2925),
    (0,4,5746432/2925),
    (0,3,-11004928/8775),
    (0,0,2019328/8775)]

def subtracted : Term → List Slot
  | .four => [
    (0,0,-72/35),
    (0,1,10),
    (0,2,-4),
    (1,0,26/7),
    (1,1,-4)]
  | .six => [
    (0,0,72/7),
    (0,1,2100/11),
    (0,2,-6384/11),
    (0,3,288),
    (0,4,-32),
    (1,0,8020/77),
    (1,1,-6440/11),
    (1,2,4768/11),
    (1,3,-64),
    (2,0,-1720/11),
    (2,1,3184/11),
    (2,2,-64),
    (3,0,336/11),
    (3,1,-32)]
  | .seven => [
    (0,0,1440/11),
    (0,1,374060/143),
    (0,2,-1122596/143),
    (0,3,3888),
    (0,4,-432),
    (1,0,200740/143),
    (1,1,-1206960/143),
    (1,2,971336/143),
    (1,3,-1216),
    (1,4,32),
    (2,0,-299148/143),
    (2,1,618896/143),
    (2,2,-16592/13),
    (2,3,64),
    (3,0,58488/143),
    (3,1,-6400/13),
    (3,2,32)]
  | .eight => [
    (0,0,-131392/2535),
    (0,1,962612632/296595),
    (0,2,-56099362736/1482975),
    (0,3,262197984/4225),
    (0,4,-377403328/12675),
    (0,5,4992),
    (0,6,-256),
    (1,0,503574248/296595),
    (1,1,-3508319504/98865),
    (1,2,131613541856/1482975),
    (1,3,-6607244096/114075),
    (1,4,1406745472/114075),
    (1,5,-768),
    (2,0,-6090003776/494325),
    (2,1,89698934816/1482975),
    (2,2,-85596434752/1482975),
    (2,3,1864386944/114075),
    (2,4,-1280),
    (3,0,6137917856/494325),
    (3,1,-1759906112/59319),
    (3,2,1408692352/114075),
    (3,3,-1280),
    (4,0,-658816/195),
    (4,1,75136/15),
    (4,2,-768),
    (5,0,3712/15),
    (5,1,-256)]

def monomials (s t:ℂ):List Slot→ℂ
  | []=>0
  | (i,j,c)::xs=>(c:ℂ)*s^i*t^j + monomials s t xs

noncomputable def newton (s t:ℂ):List Slot→ℂ
  | []=>0
  | (i,j,c)::xs=>(c:ℂ)*poch ((s+1)/2) i*poch ((t-1)/2) j+newton s t xs

def integrate : List Slot→ℚ
  | []=>0
  | (i,j,c)::xs=>c*basis i j+integrate xs

theorem factor_four (s t:ℂ):monomials s t (original .four)=
    (2-t)*(s+t-2)*newton s t (subtracted .four):=by
  norm_num [original,monomials,subtracted,newton,poch] <;> ring

theorem factor_six (s t:ℂ):monomials s t (original .six)=
    (2-t)*(s+t-2)*newton s t (subtracted .six):=by
  norm_num [original,monomials,subtracted,newton,poch] <;> ring

theorem factor_seven (s t:ℂ):monomials s t (original .seven)=
    (2-t)*(s+t-2)*newton s t (subtracted .seven):=by
  norm_num [original,monomials,subtracted,newton,poch] <;> ring

theorem factor_eight (s t:ℂ):monomials s t (original .eight)=
    (2-t)*(s+t-2)*newton s t (subtracted .eight):=by
  norm_num [original,monomials,subtracted,newton,poch] <;> ring

theorem remove_poles (c:Term) (s t:ℂ):monomials s t (original c)=
    (2-t)*(s+t-2)*newton s t (subtracted c):=by
  cases c with
  | four=>exact factor_four s t
  | six=>exact factor_six s t
  | seven=>exact factor_seven s t
  | eight=>exact factor_eight s t

def published : Term→ℚ
  | .four => 8/7
  | .six => -448/33
  | .seven => -529472/3003
  | .eight => 49716397568/342567225

theorem sphere_responses (c:Term):integrate (subtracted c)=published c:=by
  cases c <;> decide +kernel
#print axioms remove_poles
#print axioms sphere_responses
end AdS4CFT3.MellinContactSpherePolynomialProjection
