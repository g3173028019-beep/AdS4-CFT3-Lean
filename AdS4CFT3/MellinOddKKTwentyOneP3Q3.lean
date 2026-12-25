import AdS4CFT3.MellinOddKKTenTraceP3R3
import AdS4CFT3.MellinOddKKTenTraceP3R4
import AdS4CFT3.MellinOddKKTenTraceP3R5
import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
/-!
# Ward-source receipts for τ=21, charge 3, radial start 3

Every entry is evaluated against the actual four-index Mack
contraction, keeping its radial and angular descendants. No earlier
twist-19 certificate or charge interpolation node is repeated here.
-/
namespace AdS4CFT3.MellinOddKKTwentyOneP3Q3
open MellinOddKKTwentyOneSourceGrid
open MellinOddKKHigherRowCertificate (trial)
set_option maxHeartbeats 800000000
set_option maxRecDepth 300000
theorem radial3 : trial grid3 3 3 6=row3 3 := MellinOddKKTenTraceP3R3.measured
theorem radial4 : trial grid3 3 4 5=row3 4 := MellinOddKKTenTraceP3R4.measured
theorem radial5 : trial grid3 3 5 4=row3 5 := MellinOddKKTenTraceP3R5.measured
end AdS4CFT3.MellinOddKKTwentyOneP3Q3
