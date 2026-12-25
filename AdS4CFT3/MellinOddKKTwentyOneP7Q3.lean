import AdS4CFT3.MellinOddKKTenTraceP7R3
import AdS4CFT3.MellinOddKKTenTraceP7R4
import AdS4CFT3.MellinOddKKTenTraceP7R5
import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
/-!
# Ward-source receipts for τ=21, charge 7, radial start 3

Every entry is evaluated against the actual four-index Mack
contraction, keeping its radial and angular descendants. No earlier
twist-19 certificate or charge interpolation node is repeated here.
-/
namespace AdS4CFT3.MellinOddKKTwentyOneP7Q3
open MellinOddKKTwentyOneSourceGrid
open MellinOddKKHigherRowCertificate (trial)
set_option maxHeartbeats 800000000
set_option maxRecDepth 300000
theorem radial3 : trial grid7 7 3 4=row7 3 := MellinOddKKTenTraceP7R3.measured
theorem radial4 : trial grid7 7 4 3=row7 4 := MellinOddKKTenTraceP7R4.measured
theorem radial5 : trial grid7 7 5 2=row7 5 := MellinOddKKTenTraceP7R5.measured
end AdS4CFT3.MellinOddKKTwentyOneP7Q3
