import AdS4CFT3.MellinOddKKPackedSixthReplay
import AdS4CFT3.MellinOddKKSixthMeshPointJoin
/-! # The genuine sixth scalar: independent regular charges 6,7,8,9
These four necessary, previously unmeasured points evaluate the
kernel-proven cached integer trace. The output is the exact original
Mack source equation; it is not a second test of the same points. -/
namespace AdS4CFT3.MellinOddKKSixthR6Charges4
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (interval meshPoint concatenate)
open MellinOddKKSixthMeshPointJoin (singleton)
open MellinOddKKPackedSixthReplay (Test point)
set_option maxHeartbeats 170000000
set_option maxRecDepth 220000
private theorem s4:meshPoint table 6 0 4:=point (by decide +kernel : Test 6 0 4)
private theorem s5:meshPoint table 6 0 5:=point (by decide +kernel : Test 6 0 5)
private theorem s6:meshPoint table 6 0 6:=point (by decide +kernel : Test 6 0 6)
private theorem s7:meshPoint table 6 0 7:=point (by decide +kernel : Test 6 0 7)
theorem checked (_a : meshPoint table 6 0 1) (_b : meshPoint table 6 0 45) : interval table 6 0 4 4 :=
  concatenate (singleton s4) (concatenate (singleton s5) (concatenate (singleton s6) (singleton s7)))
end AdS4CFT3.MellinOddKKSixthR6Charges4
