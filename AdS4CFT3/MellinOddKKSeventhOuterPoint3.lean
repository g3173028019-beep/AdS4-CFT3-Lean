import AdS4CFT3.MellinOddKKSeventhInwardData
-- The inward Ward contractions for p=3 are run in two kernels to bound
-- memory. They are disjoint and are not repeated in the physical join.
namespace AdS4CFT3.MellinOddKKSeventhOuterPoint3
open MellinOddKKSeventhLocalCompletion (Test)
open MellinOddKKSeventhInwardData (row3 certify)
set_option maxHeartbeats 240000000
set_option maxRecDepth 250000
theorem q3:Test 3 row3 3 4 := by
  apply certify
  decide +kernel
theorem q4:Test 3 row3 4 3 := by
  apply certify
  decide +kernel
theorem q5:Test 3 row3 5 2 := by
  apply certify
  decide +kernel
end AdS4CFT3.MellinOddKKSeventhOuterPoint3
