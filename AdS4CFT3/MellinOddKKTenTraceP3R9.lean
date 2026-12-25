import AdS4CFT3.MellinOddKKTenTraceP3R9Data
/-! Assemble all descendant traces without feeding the new primary back into the equation. -/
namespace AdS4CFT3.MellinOddKKTenTraceP3R9
open MellinOddKKTwentyOneSourceGrid (grid3 row3)
open MellinOddKKIndividualTraceStrips (strip partition_strip assemble)
open MellinOddKKHigherRowCertificate (trial)
open MellinOddKKTenTraceP3R9Data
private theorem r0 : strip grid3 3 9 0 0 0 10=37492533994983378913626136275467/8839897179624509891422340480237568000 := by
  rw [show strip grid3 3 9 0 0 0 10 = strip grid3 3 9 0 0 0 5+strip grid3 3 9 0 0 5 5 from partition_strip grid3 3 9 0 0 0 5 5, r0s0]
  rw [show strip grid3 3 9 0 0 5 5 = strip grid3 3 9 0 0 5 2+strip grid3 3 9 0 0 7 3 from partition_strip grid3 3 9 0 0 5 2 3, r0s5]
  rw [show strip grid3 3 9 0 0 7 3 = strip grid3 3 9 0 0 7 1+strip grid3 3 9 0 0 8 2 from partition_strip grid3 3 9 0 0 7 1 2, r0s7]
  rw [show strip grid3 3 9 0 0 8 2 = strip grid3 3 9 0 0 8 1+strip grid3 3 9 0 0 9 1 from partition_strip grid3 3 9 0 0 8 1 1, r0s8]
  rw [r0s9]
  norm_num
private theorem r1 : strip grid3 3 9 0 1 0 9=97692773072856131553345891277/8914182029873455352694797122928640 := by
  rw [show strip grid3 3 9 0 1 0 9 = strip grid3 3 9 0 1 0 5+strip grid3 3 9 0 1 5 4 from partition_strip grid3 3 9 0 1 0 5 4, r1s0]
  rw [show strip grid3 3 9 0 1 5 4 = strip grid3 3 9 0 1 5 2+strip grid3 3 9 0 1 7 2 from partition_strip grid3 3 9 0 1 5 2 2, r1s5]
  rw [show strip grid3 3 9 0 1 7 2 = strip grid3 3 9 0 1 7 1+strip grid3 3 9 0 1 8 1 from partition_strip grid3 3 9 0 1 7 1 1, r1s7]
  rw [r1s8]
  norm_num
private theorem r2 : strip grid3 3 9 0 2 0 8=71385064332470847875614100731/4818257910405801176283979186176000 := by
  rw [show strip grid3 3 9 0 2 0 8 = strip grid3 3 9 0 2 0 5+strip grid3 3 9 0 2 5 3 from partition_strip grid3 3 9 0 2 0 5 3, r2s0]
  rw [show strip grid3 3 9 0 2 5 3 = strip grid3 3 9 0 2 5 2+strip grid3 3 9 0 2 7 1 from partition_strip grid3 3 9 0 2 5 2 1, r2s5]
  rw [r2s7]
  norm_num
private theorem r3 : strip grid3 3 9 0 3 0 7=1284299270422959805958679859/97361414542974365874159353856000 := by
  rw [show strip grid3 3 9 0 3 0 7 = strip grid3 3 9 0 3 0 5+strip grid3 3 9 0 3 5 2 from partition_strip grid3 3 9 0 3 0 5 2, r3s0]
  rw [r3s5]
  norm_num
private theorem r4 : strip grid3 3 9 0 4 0 6=1034346569587696663484982581/124622610615007188318923972935680 := by
  rw [show strip grid3 3 9 0 4 0 6 = strip grid3 3 9 0 4 0 5+strip grid3 3 9 0 4 5 1 from partition_strip grid3 3 9 0 4 0 5 1, r4s0]
  rw [r4s5]
  norm_num
private theorem r5 : strip grid3 3 9 0 5 0 5=222441943629363686019722414687/59195740042128414451488887144448000 := r5s0
private theorem r6 : strip grid3 3 9 0 6 0 4=1396788567647851327552897/1156166797697820594755642327040 := r6s0
private theorem r7 : strip grid3 3 9 0 7 0 3=34171743264136884670123/129760583355535420286828544000 := r7s0
private theorem r8 : strip grid3 3 9 0 8 0 2=12127202645397956135/346028222281427787431542784 := r8s0
private theorem r9 : strip grid3 3 9 0 9 0 0=0 := r9s0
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
theorem measured : trial grid3 3 9 0=row3 9:=by
  have e:∀i,i<9→strip grid3 3 9 0 i 0 (0+(9-i)+1)=totals i:=by
    intro i hi;interval_cases i
    · exact r0
    · exact r1
    · exact r2
    · exact r3
    · exact r4
    · exact r5
    · exact r6
    · exact r7
    · exact r8
  rw [assemble _ _ _ _ totals _ e r9]
  decide +kernel
end AdS4CFT3.MellinOddKKTenTraceP3R9
