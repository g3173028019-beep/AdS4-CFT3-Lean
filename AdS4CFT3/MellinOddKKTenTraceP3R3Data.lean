import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
import AdS4CFT3.MellinOddKKIndividualTraceStrips
/-! Individually replayable ancestor strips for a single new τ=21 Ward source. -/
namespace AdS4CFT3.MellinOddKKTenTraceP3R3Data
open MellinOddKKTwentyOneSourceGrid (grid3 row3)
open MellinOddKKIndividualTraceStrips (strip partition_strip assemble)
open MellinOddKKHigherRowCertificate (trial)
set_option maxHeartbeats 800000000
set_option maxRecDepth 270000
theorem r0s0 : strip grid3 3 3 6 0 0 5=15585264713091911307389/12589902830306768977920 := by decide +kernel
theorem r0s5 : strip grid3 3 3 6 0 5 2=-394418488647183139845/181894119938813033709568 := by decide +kernel
theorem r0s7 : strip grid3 3 3 6 0 7 1=-452596397610229873/8130402450487484874752 := by decide +kernel
theorem r0s8 : strip grid3 3 3 6 0 8 1=-10277515018771/9223372036854775808 := by decide +kernel
theorem r0s9 : strip grid3 3 3 6 0 9 1=-26163121023/9223372036854775808 := by decide +kernel
theorem r1s0 : strip grid3 3 3 6 1 0 5=11775836177423381732393/6294951415153384488960 := by decide +kernel
theorem r1s5 : strip grid3 3 3 6 1 5 2=2507854673362796377625/1955361789342240112377856 := by decide +kernel
theorem r1s7 : strip grid3 3 3 6 1 7 1=12708713637344725/11486556950398016421888 := by decide +kernel
theorem r1s8 : strip grid3 3 3 6 1 8 1=11205369747/4611686018427387904 := by decide +kernel
theorem r2s0 : strip grid3 3 3 6 2 0 5=12299089186769000677835/11645660118033761304576 := by decide +kernel
theorem r2s5 : strip grid3 3 3 6 2 5 2=-103180669962097161929/2762516946570722949464064 := by decide +kernel
theorem r2s7 : strip grid3 3 3 6 2 7 1=-11092681752425/12046876801636944052224 := by decide +kernel
theorem r3s0 : strip grid3 3 3 6 3 0 5=178620064559395697525/831832865573840093184 := by decide +kernel
theorem r3s5 : strip grid3 3 3 6 3 5 1=531056935121125/5684191248087907303424 := by decide +kernel
end AdS4CFT3.MellinOddKKTenTraceP3R3Data
