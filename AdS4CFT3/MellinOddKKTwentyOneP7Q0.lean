import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
/-!
# Ward-source receipts for τ=21, charge 7, radial start 0

Every entry is evaluated against the actual four-index Mack
contraction, keeping its radial and angular descendants. No earlier
twist-19 certificate or charge interpolation node is repeated here.
-/
namespace AdS4CFT3.MellinOddKKTwentyOneP7Q0
open MellinOddKKTwentyOneSourceGrid
open MellinOddKKHigherRowCertificate (trial)
set_option maxHeartbeats 800000000
set_option maxRecDepth 300000
theorem radial0 : trial grid7 7 0 7=row7 0 := by
  decide +kernel
theorem radial1 : trial grid7 7 1 6=row7 1 := by
  decide +kernel
theorem radial2 : trial grid7 7 2 5=row7 2 := by
  decide +kernel
end AdS4CFT3.MellinOddKKTwentyOneP7Q0
