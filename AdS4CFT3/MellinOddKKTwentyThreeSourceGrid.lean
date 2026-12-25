import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
/-!
# The four genuinely new source diagonals at τ=23

For each physical external charge p=3,5,7,9 the next row was obtained
by exact normalized original Ward subtraction using the CP51
marked descendant expression. No one-loop aggregate was used to
solve these tree entries. The literal grid at p=9 comes from
the already established sixth-diagonal rational formulas.
Individual source receipts and the complete physical spectrum
are separate from the following exact numerical candidates.
-/
namespace AdS4CFT3.MellinOddKKTwentyThreeSourceGrid
open MellinOddKKTwentyOneSourceGrid (Grid insert grid3 grid5 grid7)

def atNine:Grid
  | 0,0=>1
  | 0,1=>11/5
  | 0,2=>1287/490
  | 1,0=>3256/375
  | 1,1=>1270984/63945
  | 2,0=>55924/1305
  | 0,3=>4199/1470
  | 1,2=>160004/6615
  | 2,1=>1382485/13671
  | 3,0=>311610832/1982295
  | 0,4=>7429/2475
  | 1,3=>4652492/174825
  | 2,2=>356848462/2855475
  | 3,1=>1432611284/3769227
  | 4,0=>122762393/258075
  | 0,5=>3105/1001
  | 1,4=>1216792/43173
  | 2,3=>177512459/1278585
  | 3,2=>722364952/1518517
  | 4,1=>13122069769/11181807
  | 5,0=>11864747056/9461529
  | 0,6=>8091/2548
  | 1,5=>119944/4095
  | 2,4=>109475308/739557
  | 3,3=>1597990228/2998863
  | 4,2=>68901265163/46410975
  | 5,1=>3242343314128/1030323645
  | 6,0=>967018259768/324876825
  | _,_=>0

/-- Original source candidate at charge 9, new diagonal 7. -/
def row9:ℕ→ℚ
  | 0=>9889/3060
  | 1=>143805838/4775589
  | 2=>324005893/2095730
  | 3=>7545463600/13203099
  | 4=>10449335275/6238827
  | 5=>97342494692528/24227147763
  | 6=>918324790770116/121135738815
  | 7=>292689362793056/45013136805
  | _=>0

abbrev next9:=insert 7 atNine row9

/-- Original source candidate at charge 7, new diagonal 8. -/
def row7:ℕ→ℚ
  | 0=>2849/969
  | 1=>726363/33320
  | 2=>4603466241/49878374
  | 3=>3639095363/12574380
  | 4=>606820350546/820059149
  | 5=>91445857605/56842646
  | 6=>34930084117212/11664922997
  | 7=>14250075977211498/3154015718035
  | 8=>84925858379022/27023390485
  | _=>0

abbrev next7:=insert 8 grid7 row7

/-- Original source candidate at charge 5, new diagonal 9. -/
def row5:ℕ→ℚ
  | 0=>481/190
  | 1=>1395196/101745
  | 2=>15157981/335580
  | 3=>175094326/1526889
  | 4=>8109076379/33103980
  | 5=>1573763193976/3430859705
  | 6=>53603279577/70017545
  | 7=>9955700652528/8808207161
  | 8=>89036335039077/64367667715
  | 9=>50552566839544/64367667715
  | _=>0

abbrev next5:=insert 9 grid5 row5

/-- Original source candidate at charge 3, new diagonal 10. -/
def row3:ℕ→ℚ
  | 0=>41/21
  | 1=>35335/5586
  | 2=>98265970/6694821
  | 3=>119174137/4228308
  | 4=>56320961575/1181812086
  | 5=>19868195171/271452636
  | 6=>2772788465620/26760705699
  | 7=>1473577675495/10880726493
  | 8=>128746143482454/801546851651
  | 9=>43408045501645/270344204403
  | 10=>358135987892/4819246887
  | _=>0

abbrev next3:=insert 10 grid3 row3

end AdS4CFT3.MellinOddKKTwentyThreeSourceGrid
