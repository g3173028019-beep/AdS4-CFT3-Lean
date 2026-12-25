import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
import AdS4CFT3.MellinOddKKIndividualTraceStrips
/-! Individually replayable ancestor strips for a single new τ=21 Ward source. -/
namespace AdS4CFT3.MellinOddKKTenTraceP5R6Data
open MellinOddKKTwentyOneSourceGrid (grid5 row5)
open MellinOddKKIndividualTraceStrips (strip partition_strip assemble)
open MellinOddKKHigherRowCertificate (trial)
set_option maxHeartbeats 800000000
set_option maxRecDepth 270000
theorem r0s0 : strip grid5 5 6 2 0 0 5=62117682930911038220052587/1149896125009797956272914432 := by decide +kernel
theorem r0s5 : strip grid5 5 6 2 0 5 2=7254900411171810550875/82977085560841181272735744 := by decide +kernel
theorem r0s7 : strip grid5 5 6 2 0 7 1=1021100097017/968977607326433280 := by decide +kernel
theorem r0s8 : strip grid5 5 6 2 0 8 1=15888873/562949953421312 := by decide +kernel
theorem r1s0 : strip grid5 5 6 2 1 0 5=2563898098206251461082653/17282163169135526468911104 := by decide +kernel
theorem r1s5 : strip grid5 5 6 2 1 5 2=4778857797818621581225/64626383946424381568188416 := by decide +kernel
theorem r1s7 : strip grid5 5 6 2 1 7 1=-57644423837/541487486447124480 := by decide +kernel
theorem r2s0 : strip grid5 5 6 2 2 0 5=6714158409918344650753062941/36201194078433460659091931136 := by decide +kernel
theorem r2s5 : strip grid5 5 6 2 2 5 2=326073569625594302659/20642333938661350378045440 := by decide +kernel
theorem r3s0 : strip grid5 5 6 2 3 0 5=953751533567318597576018777/7199101095143017744705781760 := by decide +kernel
theorem r3s5 : strip grid5 5 6 2 3 5 1=-2572505759901/8567900378979368960 := by decide +kernel
theorem r4s0 : strip grid5 5 6 2 4 0 5=21644507127056847956145595057/384637687083355519502851768320 := by decide +kernel
theorem r5s0 : strip grid5 5 6 2 5 0 4=227877552701541606231193/17073760967833607932477440 := by decide +kernel
theorem r6s0 : strip grid5 5 6 2 6 0 2=580611116420745956595/423535155791221282045952 := by decide +kernel
end AdS4CFT3.MellinOddKKTenTraceP5R6Data
