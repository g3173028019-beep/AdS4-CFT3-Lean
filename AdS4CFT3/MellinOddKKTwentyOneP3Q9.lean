import AdS4CFT3.MellinOddKKTenTraceP3R9
import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
/-!
# Ward-source receipts for τ=21, charge 3, radial start 9

Every entry is evaluated against the actual four-index Mack
contraction, keeping its radial and angular descendants. No earlier
twist-19 certificate or charge interpolation node is repeated here.
-/
namespace AdS4CFT3.MellinOddKKTwentyOneP3Q9
open MellinOddKKTwentyOneSourceGrid
open MellinOddKKHigherRowCertificate (trial)
set_option maxHeartbeats 800000000
set_option maxRecDepth 300000
theorem radial9 : trial grid3 3 9 0=row3 9 := MellinOddKKTenTraceP3R9.measured
end AdS4CFT3.MellinOddKKTwentyOneP3Q9
