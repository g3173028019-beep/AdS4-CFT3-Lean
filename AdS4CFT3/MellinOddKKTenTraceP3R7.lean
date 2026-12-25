import AdS4CFT3.MellinOddKKTenTraceP3R7Data
/-! Assemble all descendant traces without feeding the new primary back into the equation. -/
namespace AdS4CFT3.MellinOddKKTenTraceP3R7
open MellinOddKKTwentyOneSourceGrid (grid3 row3)
open MellinOddKKIndividualTraceStrips (strip partition_strip assemble)
open MellinOddKKHigherRowCertificate (trial)
open MellinOddKKTenTraceP3R7Data
private theorem r0 : strip grid3 3 7 2 0 0 10=1196039790944156407681905204909/229325848126825818877377558609920 := by
  rw [show strip grid3 3 7 2 0 0 10 = strip grid3 3 7 2 0 0 5+strip grid3 3 7 2 0 5 5 from partition_strip grid3 3 7 2 0 0 5 5, r0s0]
  rw [show strip grid3 3 7 2 0 5 5 = strip grid3 3 7 2 0 5 2+strip grid3 3 7 2 0 7 3 from partition_strip grid3 3 7 2 0 5 2 3, r0s5]
  rw [show strip grid3 3 7 2 0 7 3 = strip grid3 3 7 2 0 7 1+strip grid3 3 7 2 0 8 2 from partition_strip grid3 3 7 2 0 7 1 2, r0s7]
  rw [show strip grid3 3 7 2 0 8 2 = strip grid3 3 7 2 0 8 1+strip grid3 3 7 2 0 9 1 from partition_strip grid3 3 7 2 0 8 1 1, r0s8]
  rw [r0s9]
  norm_num
private theorem r1 : strip grid3 3 7 2 1 0 9=2125627785954247703337327238202689/173696225283850018919175812945018880 := by
  rw [show strip grid3 3 7 2 1 0 9 = strip grid3 3 7 2 1 0 5+strip grid3 3 7 2 1 5 4 from partition_strip grid3 3 7 2 1 0 5 4, r1s0]
  rw [show strip grid3 3 7 2 1 5 4 = strip grid3 3 7 2 1 5 2+strip grid3 3 7 2 1 7 2 from partition_strip grid3 3 7 2 1 5 2 2, r1s5]
  rw [show strip grid3 3 7 2 1 7 2 = strip grid3 3 7 2 1 7 1+strip grid3 3 7 2 1 8 1 from partition_strip grid3 3 7 2 1 7 1 1, r1s7]
  rw [r1s8]
  norm_num
private theorem r2 : strip grid3 3 7 2 2 0 8=295397819426281469711418367694395/20626426752457189746652127787220992 := by
  rw [show strip grid3 3 7 2 2 0 8 = strip grid3 3 7 2 2 0 5+strip grid3 3 7 2 2 5 3 from partition_strip grid3 3 7 2 2 0 5 3, r2s0]
  rw [show strip grid3 3 7 2 2 5 3 = strip grid3 3 7 2 2 5 2+strip grid3 3 7 2 2 7 1 from partition_strip grid3 3 7 2 2 5 2 1, r2s5]
  rw [r2s7]
  norm_num
private theorem r3 : strip grid3 3 7 2 3 0 7=807079055030652793593938747105/77542957716004472731774916493312 := by
  rw [show strip grid3 3 7 2 3 0 7 = strip grid3 3 7 2 3 0 5+strip grid3 3 7 2 3 5 2 from partition_strip grid3 3 7 2 3 0 5 2, r3s0]
  rw [r3s5]
  norm_num
private theorem r4 : strip grid3 3 7 2 4 0 6=142045634604609049928915546137/28719613968890545456212932034560 := by
  rw [show strip grid3 3 7 2 4 0 6 = strip grid3 3 7 2 4 0 5+strip grid3 3 7 2 4 5 1 from partition_strip grid3 3 7 2 4 0 5 1, r4s0]
  rw [r4s5]
  norm_num
private theorem r5 : strip grid3 3 7 2 5 0 5=6197257641643006485893414621/4102801995555792208030418862080 := r5s0
private theorem r6 : strip grid3 3 7 2 6 0 4=1086393644996737461687527/4006642573784953328154705920 := r6s0
private theorem r7 : strip grid3 3 7 2 7 0 2=5631190100571143418345/257509374721062539483938816 := r7s0
private def totals : ℕ→ℚ
  | 0=>1196039790944156407681905204909/229325848126825818877377558609920
  | 1=>2125627785954247703337327238202689/173696225283850018919175812945018880
  | 2=>295397819426281469711418367694395/20626426752457189746652127787220992
  | 3=>807079055030652793593938747105/77542957716004472731774916493312
  | 4=>142045634604609049928915546137/28719613968890545456212932034560
  | 5=>6197257641643006485893414621/4102801995555792208030418862080
  | 6=>1086393644996737461687527/4006642573784953328154705920
  | _=>0
theorem measured : trial grid3 3 7 2=row3 7:=by
  have e:∀i,i<7→strip grid3 3 7 2 i 0 (2+(7-i)+1)=totals i:=by
    intro i hi;interval_cases i
    · exact r0
    · exact r1
    · exact r2
    · exact r3
    · exact r4
    · exact r5
    · exact r6
  rw [assemble _ _ _ _ totals _ e r7]
  decide +kernel
end AdS4CFT3.MellinOddKKTenTraceP3R7
