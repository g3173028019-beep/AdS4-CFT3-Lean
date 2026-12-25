import AdS4CFT3.MellinOddKKFastWardFiniteBand
import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
/-!
# Physical τ=21, charge 3, radial 8, spin 2: fixed ancestral trace segment
Only the indicated physical strip is reduced. The all-depth
Barnes/Mack angular identity and exact support were proved before
computing these new source contributions. No old node sampled again.
-/
namespace AdS4CFT3.MellinOddKKTwentyOneCharge3DepthEightAnalyticPart2
open MellinOddKKTwentyOneSourceGrid (grid3)
open MellinOddKKIndividualTraceStrips (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 130000

theorem strip_2_3 : strip grid3 3 8 1 2 3 3=-784500486320428059706859165/22155130776001277923364261855232:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_2_6 : strip grid3 3 8 1 2 6 2=-531152862375905/45711462101930729275392:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_3_0 : strip grid3 3 8 1 3 0 3=120494420732973460139015/138603550782431003657895936:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_3_3 : strip grid3 3 8 1 3 3 3=-263083132094540366459192555/22155130776001277923364261855232:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel
end AdS4CFT3.MellinOddKKTwentyOneCharge3DepthEightAnalyticPart2
