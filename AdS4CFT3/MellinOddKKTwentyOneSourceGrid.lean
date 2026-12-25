import AdS4CFT3.MellinOddKKNineteenIntegerChargeGrid
/-!
# The next three original-source shells for τ=21

The already amputated p=3 and p=5 triangles serve as literal lower
boundaries; neither is evaluated again. The external charge 7 enters
degree seven for the first time and uses the measured degree-six
all-charge basis. New rows are independent rational Ward proposals,
not values solved from the ten-channel one-loop constraint.
-/
namespace AdS4CFT3.MellinOddKKTwentyOneSourceGrid
open MellinOddKKNineteenIntegerChargeGrid
abbrev Grid:=ℕ→ℕ→ℚ
def insert (d:ℕ) (lower:Grid) (row:ℕ→ℚ) (i j:ℕ):ℚ:=
  if i+j=d then row i else lower i j

def atSeven : Grid
  | 0,0 => 1
  | 0,1 => 21/10
  | 0,2 => 429/175
  | 0,3 => 221/84
  | 0,4 => 2261/825
  | 0,5 => 805/286
  | 0,6 => 261/91
  | 1,0 => 93/14
  | 1,1 => 25839/1750
  | 1,2 => 502281/28420
  | 1,3 => 1037153/53900
  | 1,4 => 411723/20350
  | 1,5 => 1716795/82082
  | 2,0 => 75222/2875
  | 2,1 => 133562/2205
  | 2,2 => 6176559/83545
  | 2,3 => 40607541/498575
  | 2,4 => 46054326/533533
  | 3,0 => 239866/3045
  | 3,1 => 182336375/969122
  | 3,2 => 814131513/3490025
  | 3,3 => 303167163/1168090
  | 4,0 => 395918114/1982295
  | 4,1 => 55033939809/112518406
  | 4,2 => 12127838643/19740721
  | 5,0 => 12964117959/28917350
  | 5,1 => 17020206897/15185170
  | 6,0 => 1053995340/1148147
  | _,_ => 0

/-- Charge 7, fresh diagonal 7. -/
def row7 : ℕ → ℚ
  | 0 => 9889/3400
  | 1 => 545693/25480
  | 2 => 8779518/97825
  | 3 => 311029722/1123031
  | 4 => 2875313099/4171258
  | 5 => 1403545491/986050
  | 6 => 841821938884/360401275
  | 7 => 259532372748/148400525
  | _ => 0

abbrev grid7 := insert 7 atSeven row7

/-- Charge 5, fresh diagonal 8. -/
def row5 : ℕ → ℚ
  | 0 => 385/153
  | 1 => 91553/6750
  | 2 => 13391969/301860
  | 3 => 2873906728/25783875
  | 4 => 69791698/297947
  | 5 => 42338182166/99216351
  | 6 => 930990466119/1378004875
  | 7 => 167259009232/190800675
  | 8 => 2146798794602/4087477875
  | _ => 0

abbrev grid5 := insert 8 at5 row5

/-- Charge 3, fresh diagonal 9. -/
def row3 : ℕ → ℚ
  | 0 => 37/19
  | 1 => 8657/1377
  | 2 => 5729617/394740
  | 3 => 68493955/2475252
  | 4 => 5585555822/120668535
  | 5 => 770622546/11024039
  | 6 => 9542558347/99216351
  | 7 => 3936459107/33072117
  | 8 => 6456594247810/52287016977
  | 9 => 1018382060234/17179574451
  | _ => 0

abbrev grid3 := insert 9 at3 row3
end AdS4CFT3.MellinOddKKTwentyOneSourceGrid
