import AdS4CFT3.MellinOddKKTenTraceP5R6Data
/-! Assemble all descendant traces without feeding the new primary back into the equation. -/
namespace AdS4CFT3.MellinOddKKTenTraceP5R6
open MellinOddKKTwentyOneSourceGrid (grid5 row5)
open MellinOddKKIndividualTraceStrips (strip partition_strip assemble)
open MellinOddKKHigherRowCertificate (trial)
open MellinOddKKTenTraceP5R6Data
private theorem r0 : strip grid5 5 6 2 0 0 9=125872623069613916153348341817279/2326288731480134181953247494799360 := by
  rw [show strip grid5 5 6 2 0 0 9 = strip grid5 5 6 2 0 0 5+strip grid5 5 6 2 0 5 4 from partition_strip grid5 5 6 2 0 0 5 4, r0s0]
  rw [show strip grid5 5 6 2 0 5 4 = strip grid5 5 6 2 0 5 2+strip grid5 5 6 2 0 7 2 from partition_strip grid5 5 6 2 0 5 2 2, r0s5]
  rw [show strip grid5 5 6 2 0 7 2 = strip grid5 5 6 2 0 7 1+strip grid5 5 6 2 0 8 1 from partition_strip grid5 5 6 2 0 7 1 1, r0s7]
  rw [r0s8]
  norm_num
private theorem r1 : strip grid5 5 6 2 1 0 8=300608756879554840751497010941/2025269698411040572631584604160 := by
  rw [show strip grid5 5 6 2 1 0 8 = strip grid5 5 6 2 1 0 5+strip grid5 5 6 2 1 5 3 from partition_strip grid5 5 6 2 1 0 5 3, r1s0]
  rw [show strip grid5 5 6 2 1 5 3 = strip grid5 5 6 2 1 5 2+strip grid5 5 6 2 1 7 1 from partition_strip grid5 5 6 2 1 5 2 1, r1s5]
  rw [r1s7]
  norm_num
private theorem r2 : strip grid5 5 6 2 2 0 7=481572060598916317713009073561/2596304387812649756644249436160 := by
  rw [show strip grid5 5 6 2 2 0 7 = strip grid5 5 6 2 2 0 5+strip grid5 5 6 2 2 5 2 from partition_strip grid5 5 6 2 2 0 5 2, r2s0]
  rw [r2s5]
  norm_num
private theorem r3 : strip grid5 5 6 2 3 0 6=8106869662361526858847192541/61192359308715650829999144960 := by
  rw [show strip grid5 5 6 2 3 0 6 = strip grid5 5 6 2 3 0 5+strip grid5 5 6 2 3 5 1 from partition_strip grid5 5 6 2 3 0 5 1, r3s0]
  rw [r3s5]
  norm_num
private theorem r4 : strip grid5 5 6 2 4 0 5=21644507127056847956145595057/384637687083355519502851768320 := r4s0
private theorem r5 : strip grid5 5 6 2 5 0 4=227877552701541606231193/17073760967833607932477440 := r5s0
private theorem r6 : strip grid5 5 6 2 6 0 2=580611116420745956595/423535155791221282045952 := r6s0
private def totals : ℕ→ℚ
  | 0=>125872623069613916153348341817279/2326288731480134181953247494799360
  | 1=>300608756879554840751497010941/2025269698411040572631584604160
  | 2=>481572060598916317713009073561/2596304387812649756644249436160
  | 3=>8106869662361526858847192541/61192359308715650829999144960
  | 4=>21644507127056847956145595057/384637687083355519502851768320
  | 5=>227877552701541606231193/17073760967833607932477440
  | _=>0
theorem measured : trial grid5 5 6 2=row5 6:=by
  have e:∀i,i<6→strip grid5 5 6 2 i 0 (2+(6-i)+1)=totals i:=by
    intro i hi;interval_cases i
    · exact r0
    · exact r1
    · exact r2
    · exact r3
    · exact r4
    · exact r5
  rw [assemble _ _ _ _ totals _ e r6]
  decide +kernel
end AdS4CFT3.MellinOddKKTenTraceP5R6
