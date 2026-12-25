import AdS4CFT3.MellinOddKKTenTraceP3R5Data
/-! Assemble all descendant traces without feeding the new primary back into the equation. -/
namespace AdS4CFT3.MellinOddKKTenTraceP3R5
open MellinOddKKTwentyOneSourceGrid (grid3 row3)
open MellinOddKKIndividualTraceStrips (strip partition_strip assemble)
open MellinOddKKHigherRowCertificate (trial)
open MellinOddKKTenTraceP3R5Data
private theorem r0 : strip grid3 3 5 4 0 0 10=9982132947309505485843917721/59942837753404709545013411840 := by
  rw [show strip grid3 3 5 4 0 0 10 = strip grid3 3 5 4 0 0 5+strip grid3 3 5 4 0 5 5 from partition_strip grid3 3 5 4 0 0 5 5, r0s0]
  rw [show strip grid3 3 5 4 0 5 5 = strip grid3 3 5 4 0 5 2+strip grid3 3 5 4 0 7 3 from partition_strip grid3 3 5 4 0 5 2 3, r0s5]
  rw [show strip grid3 3 5 4 0 7 3 = strip grid3 3 5 4 0 7 1+strip grid3 3 5 4 0 8 2 from partition_strip grid3 3 5 4 0 7 1 2, r0s7]
  rw [show strip grid3 3 5 4 0 8 2 = strip grid3 3 5 4 0 8 1+strip grid3 3 5 4 0 9 1 from partition_strip grid3 3 5 4 0 8 1 1, r0s8]
  rw [r0s9]
  norm_num
private theorem r1 : strip grid3 3 5 4 1 0 9=5976674410486943481843809595343/17803022812761198734868983316480 := by
  rw [show strip grid3 3 5 4 1 0 9 = strip grid3 3 5 4 1 0 5+strip grid3 3 5 4 1 5 4 from partition_strip grid3 3 5 4 1 0 5 4, r1s0]
  rw [show strip grid3 3 5 4 1 5 4 = strip grid3 3 5 4 1 5 2+strip grid3 3 5 4 1 7 2 from partition_strip grid3 3 5 4 1 5 2 2, r1s5]
  rw [show strip grid3 3 5 4 1 7 2 = strip grid3 3 5 4 1 7 1+strip grid3 3 5 4 1 8 1 from partition_strip grid3 3 5 4 1 7 1 1, r1s7]
  rw [r1s8]
  norm_num
private theorem r2 : strip grid3 3 5 4 2 0 8=17240335853083491715993960073/55634446289878746046465572864 := by
  rw [show strip grid3 3 5 4 2 0 8 = strip grid3 3 5 4 2 0 5+strip grid3 3 5 4 2 5 3 from partition_strip grid3 3 5 4 2 0 5 3, r2s0]
  rw [show strip grid3 3 5 4 2 5 3 = strip grid3 3 5 4 2 5 2+strip grid3 3 5 4 2 7 1 from partition_strip grid3 3 5 4 2 5 2 1, r2s5]
  rw [r2s7]
  norm_num
private theorem r3 : strip grid3 3 5 4 3 0 7=910804544034590149117687/5776001483583756856983552 := by
  rw [show strip grid3 3 5 4 3 0 7 = strip grid3 3 5 4 3 0 5+strip grid3 3 5 4 3 5 2 from partition_strip grid3 3 5 4 3 0 5 2, r3s0]
  rw [r3s5]
  norm_num
private theorem r4 : strip grid3 3 5 4 4 0 6=127208052084408079121728087/2943621496818981272299765760 := by
  rw [show strip grid3 3 5 4 4 0 6 = strip grid3 3 5 4 4 0 5+strip grid3 3 5 4 4 5 1 from partition_strip grid3 3 5 4 4 0 5 1, r4s0]
  rw [r4s5]
  norm_num
private theorem r5 : strip grid3 3 5 4 5 0 4=1754651788534122556673/349266907548526491729920 := r5s0
private def totals : ℕ→ℚ
  | 0=>9982132947309505485843917721/59942837753404709545013411840
  | 1=>5976674410486943481843809595343/17803022812761198734868983316480
  | 2=>17240335853083491715993960073/55634446289878746046465572864
  | 3=>910804544034590149117687/5776001483583756856983552
  | 4=>127208052084408079121728087/2943621496818981272299765760
  | _=>0
theorem measured : trial grid3 3 5 4=row3 5:=by
  have e:∀i,i<5→strip grid3 3 5 4 i 0 (4+(5-i)+1)=totals i:=by
    intro i hi;interval_cases i
    · exact r0
    · exact r1
    · exact r2
    · exact r3
    · exact r4
  rw [assemble _ _ _ _ totals _ e r5]
  decide +kernel
end AdS4CFT3.MellinOddKKTenTraceP3R5
