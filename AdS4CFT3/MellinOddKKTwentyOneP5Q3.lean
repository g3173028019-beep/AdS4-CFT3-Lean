import AdS4CFT3.MellinOddKKTenTraceP5R4
import AdS4CFT3.MellinOddKKTenTraceP5R5
import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
/-!
# Ward-source receipts for τ=21, charge 5, radial start 3

Every entry is evaluated against the actual four-index Mack
contraction, keeping its radial and angular descendants. No earlier
twist-19 certificate or charge interpolation node is repeated here.
-/
namespace AdS4CFT3.MellinOddKKTwentyOneP5Q3
open MellinOddKKTwentyOneSourceGrid
open MellinOddKKHigherRowCertificate (trial)
set_option maxHeartbeats 800000000
set_option maxRecDepth 300000
theorem radial3 : trial grid5 5 3 5=row5 3 := by
  decide +kernel
theorem radial4 : trial grid5 5 4 4=row5 4 := MellinOddKKTenTraceP5R4.measured
theorem radial5 : trial grid5 5 5 3=row5 5 := MellinOddKKTenTraceP5R5.measured
end AdS4CFT3.MellinOddKKTwentyOneP5Q3
