import AdS4CFT3.MellinOddKKTenTraceP3R6
import AdS4CFT3.MellinOddKKTenTraceP3R7
import AdS4CFT3.MellinOddKKTenTraceP3R8
import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
/-!
# Ward-source receipts for τ=21, charge 3, radial start 6

Every entry is evaluated against the actual four-index Mack
contraction, keeping its radial and angular descendants. No earlier
twist-19 certificate or charge interpolation node is repeated here.
-/
namespace AdS4CFT3.MellinOddKKTwentyOneP3Q6
open MellinOddKKTwentyOneSourceGrid
open MellinOddKKHigherRowCertificate (trial)
set_option maxHeartbeats 800000000
set_option maxRecDepth 300000
theorem radial6 : trial grid3 3 6 3=row3 6 := MellinOddKKTenTraceP3R6.measured
theorem radial7 : trial grid3 3 7 2=row3 7 := MellinOddKKTenTraceP3R7.measured
theorem radial8 : trial grid3 3 8 1=row3 8 := MellinOddKKTenTraceP3R8.measured
end AdS4CFT3.MellinOddKKTwentyOneP3Q6
