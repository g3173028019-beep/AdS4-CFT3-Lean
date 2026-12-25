import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
import AdS4CFT3.MellinOddKKIndividualTraceStrips
/-! Individually replayable ancestor strips for a single new τ=21 Ward source. -/
namespace AdS4CFT3.MellinOddKKTenTraceP3R2Data
open MellinOddKKTwentyOneSourceGrid (grid3 row3)
open MellinOddKKIndividualTraceStrips (strip partition_strip assemble)
open MellinOddKKHigherRowCertificate (trial)
set_option maxHeartbeats 800000000
set_option maxRecDepth 270000
theorem r0s0 : strip grid3 3 2 7 0 0 5=38763596238382250269831/16786537107075691970560 := by decide +kernel
theorem r0s5 : strip grid3 3 2 7 0 5 2=3153771465093258255/479615345916448342016 := by decide +kernel
theorem r0s7 : strip grid3 3 2 7 0 7 1=924243532320235743/32521609801949939499008 := by decide +kernel
theorem r0s8 : strip grid3 3 2 7 0 8 1=14208762095253/36893488147419103232 := by decide +kernel
theorem r0s9 : strip grid3 3 2 7 0 9 1=187166942703/258254417031933722624 := by decide +kernel
theorem r1s0 : strip grid3 3 2 7 1 0 5=11211437785656367674411/4196634276768922992640 := by decide +kernel
theorem r1s5 : strip grid3 3 2 7 1 5 2=-29816306604700875/47269781688880726016 := by decide +kernel
theorem r1s7 : strip grid3 3 2 7 1 7 1=-1203144995378425/5105136422399118409728 := by decide +kernel
theorem r1s8 : strip grid3 3 2 7 1 8 1=-24996594051/64563604257983430656 := by decide +kernel
theorem r2s0 : strip grid3 3 2 7 2 0 5=355115461597706430555/419663427676892299264 := by decide +kernel
theorem r2s5 : strip grid3 3 2 7 2 5 2=168686593534490933/33183386745594269663232 := by decide +kernel
end AdS4CFT3.MellinOddKKTenTraceP3R2Data
