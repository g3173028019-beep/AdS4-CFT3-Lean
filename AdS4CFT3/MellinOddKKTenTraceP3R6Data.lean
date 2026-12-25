import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
import AdS4CFT3.MellinOddKKIndividualTraceStrips
/-! Individually replayable ancestor strips for a single new τ=21 Ward source. -/
namespace AdS4CFT3.MellinOddKKTenTraceP3R6Data
open MellinOddKKTwentyOneSourceGrid (grid3 row3)
open MellinOddKKIndividualTraceStrips (strip partition_strip assemble)
open MellinOddKKHigherRowCertificate (trial)
set_option maxHeartbeats 800000000
set_option maxRecDepth 270000
theorem r0s0 : strip grid3 3 6 3 0 0 5=2011588702243264623807577/53903542867168865005076480 := by decide +kernel
theorem r0s5 : strip grid3 3 6 3 0 5 2=94359701251456275272895/344237464079827710249009152 := by decide +kernel
theorem r0s7 : strip grid3 3 6 3 0 7 1=-5145302462617317/2159638150910738169856 := by decide +kernel
theorem r0s8 : strip grid3 3 6 3 0 8 1=2042796957201/3602879701896396800 := by decide +kernel
theorem r0s9 : strip grid3 3 6 3 0 9 1=23155865733/3602879701896396800 := by decide +kernel
theorem r1s0 : strip grid3 3 6 3 1 0 5=563193711833125226737460221/6832274058413653639393443840 := by decide +kernel
theorem r1s5 : strip grid3 3 6 3 1 5 2=61389393513095032566375/462569092357268485647106048 := by decide +kernel
theorem r1s7 : strip grid3 3 6 3 1 7 1=-91107725073365/59825817449989668864 := by decide +kernel
theorem r1s8 : strip grid3 3 6 3 1 8 1=-12504543051/900719925474099200 := by decide +kernel
theorem r2s0 : strip grid3 3 6 3 2 0 5=31777737510461036330690971805/364160207313447738979670556672 := by decide +kernel
theorem r2s5 : strip grid3 3 6 3 2 5 2=115980109068219701683579/10528225457453862888199421952 := by decide +kernel
theorem r2s7 : strip grid3 3 6 3 2 7 1=1061039124145/62744150008525750272 := by decide +kernel
theorem r3s0 : strip grid3 3 6 3 3 0 5=1175621335864526370260893567/21509462794612984582590431232 := by decide +kernel
theorem r3s5 : strip grid3 3 6 3 3 5 2=-56521836662957015105/22118120708936686739914752 := by decide +kernel
theorem r4s0 : strip grid3 3 6 3 4 0 5=145873546229588244076059664267/6990575408249219989341890150400 := by decide +kernel
theorem r4s5 : strip grid3 3 6 3 4 5 1=99995413103355/11405588984497335959552 := by decide +kernel
theorem r5s0 : strip grid3 3 6 3 5 0 5=87004947510983701389606703/19204877495190164805884313600 := by decide +kernel
theorem r6s0 : strip grid3 3 6 3 6 0 3=53280361603815002823775/123380172280146116921524224 := by decide +kernel
end AdS4CFT3.MellinOddKKTenTraceP3R6Data
