import AdS4CFT3.MellinOddKKSeventhInwardData
-- The inward Ward contractions for p=47 are run in two kernels to bound
-- memory. They are disjoint and are not repeated in the physical join.
namespace AdS4CFT3.MellinOddKKSeventhOuterPoint47
open MellinOddKKSeventhLocalCompletion (Test)
open MellinOddKKSeventhInwardData (row47 certify)
set_option maxHeartbeats 240000000
set_option maxRecDepth 250000
theorem q3:Test 47 row47 3 4 := by
  apply certify
  decide +kernel
theorem q4:Test 47 row47 4 3 := by
  apply certify
  decide +kernel
theorem q5:Test 47 row47 5 2 := by
  apply certify
  decide +kernel
end AdS4CFT3.MellinOddKKSeventhOuterPoint47
