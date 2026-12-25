import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
import AdS4CFT3.MellinOddKKIndividualTraceStrips
/-! Individually replayable ancestor strips for a single new τ=21 Ward source. -/
namespace AdS4CFT3.MellinOddKKTenTraceP3R5Data
open MellinOddKKTwentyOneSourceGrid (grid3 row3)
open MellinOddKKIndividualTraceStrips (strip partition_strip assemble)
open MellinOddKKHigherRowCertificate (trial)
set_option maxHeartbeats 800000000
set_option maxRecDepth 270000
theorem r0s0 : strip grid3 3 5 4 0 0 5=19128452265840932522513349/115078531399703617958051840 := by decide +kernel
theorem r0s5 : strip grid3 3 5 4 0 5 2=568472433040616406043905/1752481635315486524904046592 := by decide +kernel
theorem r0s7 : strip grid3 3 5 4 0 7 1=-16494487303242663/1016300306310935609344 := by decide +kernel
theorem r0s8 : strip grid3 3 5 4 0 8 1=-8458234986201/5764607523034234880 := by decide +kernel
theorem r0s9 : strip grid3 3 5 4 0 9 1=-9923942457/1152921504606846976 := by decide +kernel
theorem r1s0 : strip grid3 3 5 4 1 0 5=50248202822349204500220347/149602090819614703345467392 := by decide +kernel
theorem r1s5 : strip grid3 3 5 4 1 5 2=-3216460865177051945440875/18839177579641480142718500864 := by decide +kernel
theorem r1s7 : strip grid3 3 5 4 1 7 1=465584136072055/159535513199972450304 := by decide +kernel
theorem r1s8 : strip grid3 3 5 4 1 8 1=41086355739/2882303761517117440 := by decide +kernel
theorem r2s0 : strip grid3 3 5 4 2 0 5=237654344092940153791403045/766710715450525354645520384 := by decide +kernel
theorem r2s5 : strip grid3 3 5 4 2 5 2=-35618657766021831723161/444630939379650318053670912 := by decide +kernel
theorem r2s7 : strip grid3 3 5 4 2 7 1=-1061039124145/83658866678034333696 := by decide +kernel
theorem r3s0 : strip grid3 3 5 4 3 0 5=371333083164408768190040983/2354897197455185017839812608 := by decide +kernel
theorem r3s5 : strip grid3 3 5 4 3 5 2=265631342730278954345/117963310447662329279545344 := by decide +kernel
theorem r4s0 : strip grid3 3 5 4 4 0 5=5916653949711567778457393/136912627759022384758128640 := by decide +kernel
theorem r4s5 : strip grid3 3 5 4 4 5 1=-14285059014765/5367335992704628686848 := by decide +kernel
theorem r5s0 : strip grid3 3 5 4 5 0 4=1754651788534122556673/349266907548526491729920 := by decide +kernel
end AdS4CFT3.MellinOddKKTenTraceP3R5Data
