import AdS4CFT3.MellinOddKKTwentyOneP3Level2
import AdS4CFT3.MellinOddKKTwentyOneP3Level1
import AdS4CFT3.MellinOddKKTwentyOneP3Primary
import AdS4CFT3.MellinOddKKTenTraceP3R2
import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
/-!
# Ward-source receipts for τ=21, charge 3, radial start 0

Every entry is evaluated against the actual four-index Mack
contraction, keeping its radial and angular descendants. No earlier
twist-19 certificate or charge interpolation node is repeated here.
-/
namespace AdS4CFT3.MellinOddKKTwentyOneP3Q0
open MellinOddKKTwentyOneSourceGrid
open MellinOddKKHigherRowCertificate (trial)
set_option maxHeartbeats 800000000
set_option maxRecDepth 300000
theorem radial0 : trial grid3 3 0 9=row3 0 := MellinOddKKTwentyOneP3Primary.measured
theorem radial1 : trial grid3 3 1 8=row3 1 := MellinOddKKTwentyOneP3Level1.measured
theorem radial2 : trial grid3 3 2 7=row3 2 := MellinOddKKTenTraceP3R2.measured
end AdS4CFT3.MellinOddKKTwentyOneP3Q0
