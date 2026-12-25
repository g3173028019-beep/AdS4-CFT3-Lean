import AdS4CFT3.MellinOddKKTenTraceP7R6
import AdS4CFT3.MellinOddKKTenTraceP7R7
import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
/-!
# Ward-source receipts for τ=21, charge 7, radial start 6

Every entry is evaluated against the actual four-index Mack
contraction, keeping its radial and angular descendants. No earlier
twist-19 certificate or charge interpolation node is repeated here.
-/
namespace AdS4CFT3.MellinOddKKTwentyOneP7Q6
open MellinOddKKTwentyOneSourceGrid
open MellinOddKKHigherRowCertificate (trial)
set_option maxHeartbeats 800000000
set_option maxRecDepth 300000
theorem radial6 : trial grid7 7 6 1=row7 6 := MellinOddKKTenTraceP7R6.measured
theorem radial7 : trial grid7 7 7 0=row7 7 := MellinOddKKTenTraceP7R7.measured
end AdS4CFT3.MellinOddKKTwentyOneP7Q6
