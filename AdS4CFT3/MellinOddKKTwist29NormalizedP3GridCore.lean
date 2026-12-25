import AdS4CFT3.MellinOddKKTwist27NormalizedP3Grid
import AdS4CFT3.MellinOddKKTwist29SourceGrid
/-!
# Original τ29 normalized p3 candidate definitions only

The unique original row and grid definitions are moved verbatim
under their original namespace. The full original module imports this
core and retains its previously checked edge/conversion/absolute
proofs. This does not assert physicality of the new candidate rows.
-/
namespace AdS4CFT3.MellinOddKKTwist29NormalizedP3Grid
open MellinOddKKTwentyOneSourceGrid (insert)
def row : ℕ→ℚ
  | 0=>1
  | 1=>427625/1626016
  | 2=>55957483475/1303349576256
  | 3=>2004073883/360473997312
  | 4=>1780645751346595/2851760739726852096
  | 5=>192202715884347/3024756857146179584
  | 6=>895039800257491875/149043381757449425911808
  | 7=>11334095972810976625/21191249969676418795175936
  | 8=>463527716926836998865/10236346032659244020853112832
  | 9=>22775256803744325870275/6223698387856820364678692601856
  | 10=>1969525332777218570123/6981008932826968983550904238080
  | 11=>331892026169043403525/16118315817921626154362537508864
  | 12=>1380406856839477460860295/994693505755579393238020914747015168
  | 13=>8807869900279817863/113415872426630665483874539143168
  | _=>0

abbrev grid:=insert 13 MellinOddKKTwist27NormalizedP3Grid.grid row

end AdS4CFT3.MellinOddKKTwist29NormalizedP3Grid
