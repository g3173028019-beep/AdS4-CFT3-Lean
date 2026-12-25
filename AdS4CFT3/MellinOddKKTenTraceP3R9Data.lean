import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
import AdS4CFT3.MellinOddKKIndividualTraceStrips
/-! Individually replayable ancestor strips for a single new τ=21 Ward source. -/
namespace AdS4CFT3.MellinOddKKTenTraceP3R9Data
open MellinOddKKTwentyOneSourceGrid (grid3 row3)
open MellinOddKKIndividualTraceStrips (strip partition_strip assemble)
open MellinOddKKHigherRowCertificate (trial)
set_option maxHeartbeats 800000000
set_option maxRecDepth 270000
theorem r0s0 : strip grid3 3 9 0 0 0 5=20580379035904441413415919/4776491596194545356825952256000 := by decide +kernel
theorem r0s5 : strip grid3 3 9 0 0 5 2=-222193042886612616339/3396271409001871605581742080 := by decide +kernel
theorem r0s7 : strip grid3 3 9 0 0 7 1=-138095708153403/64114257605162539417600 := by decide +kernel
theorem r0s8 : strip grid3 3 9 0 0 8 1=2758902003/14546626796406702080 := by decide +kernel
theorem r0s9 : strip grid3 3 9 0 0 9 1=-47941751/5989787504402759680 := by decide +kernel
theorem r1s0 : strip grid3 3 9 0 1 0 5=41054541732284476300714651/3725663445031745378324242759680 := by decide +kernel
theorem r1s5 : strip grid3 3 9 0 1 5 2=-25488496581825923895/429528442903177879529455616 := by decide +kernel
theorem r1s7 : strip grid3 3 9 0 1 7 1=-1005617048579/1207733689771666440192 := by decide +kernel
theorem r1s8 : strip grid3 3 9 0 1 8 1=1786363293/50913193787423457280 := by decide +kernel
theorem r2s0 : strip grid3 3 9 0 2 0 5=3541775318540924942456588117/238675314447346188298896801792000 := by decide +kernel
theorem r2s5 : strip grid3 3 9 0 2 5 2=-152991404829749407847/6462638394642438156818841600 := by decide +kernel
theorem r2s7 : strip grid3 3 9 0 2 7 1=-30315403547/316661882074278395904 := by decide +kernel
theorem r3s0 : strip grid3 3 9 0 3 0 5=164449379900593439891596917827/12462261061500718831892397293568000 := by decide +kernel
theorem r3s5 : strip grid3 3 9 0 3 5 2=-15929696013640672501/3360571965214067841545797632 := by decide +kernel
theorem r4s0 : strip grid3 3 9 0 4 0 5=2068790937888161677923188257/249245221230014376637847945871360 := by decide +kernel
theorem r4s5 : strip grid3 3 9 0 4 5 1=-1818098420061/4633520524952042733568 := by decide +kernel
theorem r5s0 : strip grid3 3 9 0 5 0 5=222441943629363686019722414687/59195740042128414451488887144448000 := by decide +kernel
theorem r6s0 : strip grid3 3 9 0 6 0 4=1396788567647851327552897/1156166797697820594755642327040 := by decide +kernel
theorem r7s0 : strip grid3 3 9 0 7 0 3=34171743264136884670123/129760583355535420286828544000 := by decide +kernel
theorem r8s0 : strip grid3 3 9 0 8 0 2=12127202645397956135/346028222281427787431542784 := by decide +kernel
theorem r9s0 : strip grid3 3 9 0 9 0 0=0 := by decide +kernel
end AdS4CFT3.MellinOddKKTenTraceP3R9Data
