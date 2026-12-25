import AdS4CFT3.MellinOddKKTenTraceP5R6
import AdS4CFT3.MellinOddKKTenTraceP5R7
import AdS4CFT3.MellinOddKKTenTraceP5R8
import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
/-!
# Ward-source receipts for τ=21, charge 5, radial start 6

Every entry is evaluated against the actual four-index Mack
contraction, keeping its radial and angular descendants. No earlier
twist-19 certificate or charge interpolation node is repeated here.
-/
namespace AdS4CFT3.MellinOddKKTwentyOneP5Q6
open MellinOddKKTwentyOneSourceGrid
open MellinOddKKHigherRowCertificate (trial)
set_option maxHeartbeats 800000000
set_option maxRecDepth 300000
theorem radial6 : trial grid5 5 6 2=row5 6 := MellinOddKKTenTraceP5R6.measured
theorem radial7 : trial grid5 5 7 1=row5 7 := MellinOddKKTenTraceP5R7.measured
theorem radial8 : trial grid5 5 8 0=row5 8 := MellinOddKKTenTraceP5R8.measured
end AdS4CFT3.MellinOddKKTwentyOneP5Q6
