import AdS4CFT3.MellinOddKKSeventhInwardData
-- The inward Ward contractions for p=47 are run in two kernels to bound
-- memory. They are disjoint and are not repeated in the physical join.
namespace AdS4CFT3.MellinOddKKSeventhInnerPoint47
open MellinOddKKSeventhLocalCompletion (Test)
open MellinOddKKSeventhInwardData (row47 certify)
set_option maxHeartbeats 240000000
set_option maxRecDepth 250000
theorem q6:Test 47 row47 6 1 := by
  apply certify
  decide +kernel
theorem q7:Test 47 row47 7 0 := by
  apply certify
  decide +kernel
end AdS4CFT3.MellinOddKKSeventhInnerPoint47
