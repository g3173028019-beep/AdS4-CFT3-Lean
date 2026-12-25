import AdS4CFT3.MellinOddKKTwentyOneP5Level2
import AdS4CFT3.MellinOddKKTwentyOneP5Level1
import AdS4CFT3.MellinOddKKTwentyOneP5Primary
import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
/-!
# Ward-source receipts for τ=21, charge 5, radial start 0

Every entry is evaluated against the actual four-index Mack
contraction, keeping its radial and angular descendants. No earlier
twist-19 certificate or charge interpolation node is repeated here.
-/
namespace AdS4CFT3.MellinOddKKTwentyOneP5Q0
open MellinOddKKTwentyOneSourceGrid
open MellinOddKKHigherRowCertificate (trial)
set_option maxHeartbeats 800000000
set_option maxRecDepth 300000
theorem radial0 : trial grid5 5 0 8=row5 0 := MellinOddKKTwentyOneP5Primary.measured
theorem radial1 : trial grid5 5 1 7=row5 1 := MellinOddKKTwentyOneP5Level1.measured
theorem radial2 : trial grid5 5 2 6=row5 2 := MellinOddKKTwentyOneP5Level2.measured
end AdS4CFT3.MellinOddKKTwentyOneP5Q0
