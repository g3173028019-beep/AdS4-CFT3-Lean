import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
import AdS4CFT3.MellinOddKKIndividualTraceStrips
/-! Individually replayable ancestor strips for a single new τ=21 Ward source. -/
namespace AdS4CFT3.MellinOddKKTenTraceP7R3Data
open MellinOddKKTwentyOneSourceGrid (grid7 row7)
open MellinOddKKIndividualTraceStrips (strip partition_strip assemble)
open MellinOddKKHigherRowCertificate (trial)
set_option maxHeartbeats 800000000
set_option maxRecDepth 270000
theorem r0s0 : strip grid7 7 3 4 0 0 3=7695902589751696785/834432568458739712 := by decide +kernel
theorem r0s3 : strip grid7 7 3 4 0 3 2=107688186260708561588175/855703923493889904738304 := by decide +kernel
theorem r0s5 : strip grid7 7 3 4 0 5 1=-167795258970884625/76421019126896525312 := by decide +kernel
theorem r0s6 : strip grid7 7 3 4 0 6 1=-7451054199325/82753643152932864 := by decide +kernel
theorem r0s7 : strip grid7 7 3 4 0 7 1=-1831294465/5066549580791808 := by decide +kernel
theorem r1s0 : strip grid7 7 3 4 1 0 3=12454576297917778425/677976461872726016 := by decide +kernel
theorem r1s3 : strip grid7 7 3 4 1 3 2=10496372869734275567475/202171806100204757712896 := by decide +kernel
theorem r1s5 : strip grid7 7 3 4 1 5 1=1428364912297725/5776007259591016448 := by decide +kernel
theorem r1s6 : strip grid7 7 3 4 1 6 1=14256229625/17732923532771328 := by decide +kernel
theorem r2s0 : strip grid7 7 3 4 2 0 3=516553894513614713225/40763334770097651712 := by decide +kernel
theorem r2s3 : strip grid7 7 3 4 2 3 2=-1547364057524805869001/106962990436736238092288 := by decide +kernel
theorem r2s5 : strip grid7 7 3 4 2 5 1=-202082555565/275352895967199232 := by decide +kernel
theorem r3s0 : strip grid7 7 3 4 3 0 3=10761818005932849915/3583589869898694656 := by decide +kernel
theorem r3s3 : strip grid7 7 3 4 3 3 1=5849283922371/43366937622740992 := by decide +kernel
end AdS4CFT3.MellinOddKKTenTraceP7R3Data
