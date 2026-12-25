import AdS4CFT3.MellinOddKKTwentyOneCharge3DepthNineAnalyticPart0
import AdS4CFT3.MellinOddKKTwentyOneCharge3DepthNineAnalyticPart1
import AdS4CFT3.MellinOddKKTwentyOneCharge3DepthNineAnalyticPart2
import AdS4CFT3.MellinOddKKTwentyOneCharge3DepthNineAnalyticPart3
import AdS4CFT3.MellinOddKKTwentyOneCharge3DepthNineAnalyticPart4
/-!
# Restore exactly the full original Ward equation at τ=21, (3,9,J=0)

Every newly contributing primary and descendant strip is independently
checked with the analytic marked spin-cap. The last angular strip
contains only lower spin and therefore never inserts the unknown
being solved. The data are not inferred by fitting a loop norm.
-/
namespace AdS4CFT3.MellinOddKKTwentyOneCharge3DepthNine
open MellinOddKKTwentyOneSourceGrid (grid3 row3)
open MellinOddKKIndividualTraceStrips (strip assemble partition_strip)
open MellinOddKKHigherRowCertificate (trial)
set_option maxRecDepth 40000

private theorem trace_0:strip grid3 3 9 0 0 0 10=37492533994983378913626136275467/8839897179624509891422340480237568000:=by
  rw [show 10=3+7 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyOneCharge3DepthNineAnalyticPart0.strip_0_0]
  rw [show 7=3+4 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyOneCharge3DepthNineAnalyticPart0.strip_0_3]
  rw [show 4=3+1 by decide,partition_strip,show 6+3=9 by decide,MellinOddKKTwentyOneCharge3DepthNineAnalyticPart0.strip_0_6]
  rw [MellinOddKKTwentyOneCharge3DepthNineAnalyticPart0.strip_0_9]
  norm_num

private theorem trace_1:strip grid3 3 9 0 1 0 9=97692773072856131553345891277/8914182029873455352694797122928640:=by
  rw [show 9=3+6 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyOneCharge3DepthNineAnalyticPart1.strip_1_0]
  rw [show 6=3+3 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyOneCharge3DepthNineAnalyticPart1.strip_1_3]
  rw [MellinOddKKTwentyOneCharge3DepthNineAnalyticPart1.strip_1_6]
  norm_num

private theorem trace_2:strip grid3 3 9 0 2 0 8=71385064332470847875614100731/4818257910405801176283979186176000:=by
  rw [show 8=3+5 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyOneCharge3DepthNineAnalyticPart1.strip_2_0]
  rw [show 5=3+2 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyOneCharge3DepthNineAnalyticPart2.strip_2_3]
  rw [MellinOddKKTwentyOneCharge3DepthNineAnalyticPart2.strip_2_6]
  norm_num

private theorem trace_3:strip grid3 3 9 0 3 0 7=1284299270422959805958679859/97361414542974365874159353856000:=by
  rw [show 7=3+4 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyOneCharge3DepthNineAnalyticPart2.strip_3_0]
  rw [show 4=3+1 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyOneCharge3DepthNineAnalyticPart2.strip_3_3]
  rw [MellinOddKKTwentyOneCharge3DepthNineAnalyticPart3.strip_3_6]
  norm_num

private theorem trace_4:strip grid3 3 9 0 4 0 6=1034346569587696663484982581/124622610615007188318923972935680:=by
  rw [show 6=3+3 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyOneCharge3DepthNineAnalyticPart3.strip_4_0]
  rw [MellinOddKKTwentyOneCharge3DepthNineAnalyticPart3.strip_4_3]
  norm_num

private theorem trace_5:strip grid3 3 9 0 5 0 5=222441943629363686019722414687/59195740042128414451488887144448000:=by
  rw [show 5=3+2 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyOneCharge3DepthNineAnalyticPart3.strip_5_0]
  rw [MellinOddKKTwentyOneCharge3DepthNineAnalyticPart4.strip_5_3]
  norm_num

private theorem trace_6:strip grid3 3 9 0 6 0 4=1396788567647851327552897/1156166797697820594755642327040:=by
  exact MellinOddKKTwentyOneCharge3DepthNineAnalyticPart4.strip_6_0

private theorem trace_7:strip grid3 3 9 0 7 0 3=34171743264136884670123/129760583355535420286828544000:=by
  exact MellinOddKKTwentyOneCharge3DepthNineAnalyticPart4.strip_7_0

private theorem trace_8:strip grid3 3 9 0 8 0 2=12127202645397956135/346028222281427787431542784:=by
  exact MellinOddKKTwentyOneCharge3DepthNineAnalyticPart4.strip_8_0

private theorem trace_9:strip grid3 3 9 0 9 0 0=0:=by
  rfl

private def totals : ℕ→ℚ
  | 0=>37492533994983378913626136275467/8839897179624509891422340480237568000
  | 1=>97692773072856131553345891277/8914182029873455352694797122928640
  | 2=>71385064332470847875614100731/4818257910405801176283979186176000
  | 3=>1284299270422959805958679859/97361414542974365874159353856000
  | 4=>1034346569587696663484982581/124622610615007188318923972935680
  | 5=>222441943629363686019722414687/59195740042128414451488887144448000
  | 6=>1396788567647851327552897/1156166797697820594755642327040
  | 7=>34171743264136884670123/129760583355535420286828544000
  | 8=>12127202645397956135/346028222281427787431542784
  | _=>0

theorem original : trial grid3 3 9 0=row3 9:=by
  have ancestry:∀i,i<9→strip grid3 3 9 0 i 0 (0+(9-i)+1)=totals i:=by
    intro i hi
    interval_cases i
    · exact trace_0
    · exact trace_1
    · exact trace_2
    · exact trace_3
    · exact trace_4
    · exact trace_5
    · exact trace_6
    · exact trace_7
    · exact trace_8
  rw [assemble _ _ _ _ totals _ ancestry trace_9]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwentyOneCharge3DepthNine
