import AdS4CFT3.MellinOddKKTwist29Charge3Depth13Band2NormShell2Spin0
import AdS4CFT3.MellinOddKKTwist29Charge3Depth13Band2NormShell2Spin2
import AdS4CFT3.MellinOddKKTwist29Charge3Depth13Band2NormShell2Spin4
import AdS4CFT3.MellinOddKKTwist29Charge3Depth13Band2NormShell2Spin5
import AdS4CFT3.MellinOddKKTwist29Charge3Depth13Band2NormShell2Spin6
import AdS4CFT3.MellinOddKKTwist29Charge3Depth13Band2NormShell2Spin7
import AdS4CFT3.MellinOddKKTwist29Charge3Depth13Band2NormShell2Spin8
import AdS4CFT3.MellinOddKKTwist29Charge3Depth13Band2NormShell2Spin9
import AdS4CFT3.MellinOddKKTwist29Charge3Depth13Band2NormShell2Spin10
import AdS4CFT3.MellinOddKKTwist29Charge3Depth13Band2NormShell2Spin11
/-! Exact original normalized single radial-shell glue. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth13Band2NormShell2
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
theorem measured : strip grid 3 13 0 2 0 12=410848106000957545536424334246886053909261/6521338161736461146043637253386833260426821632000 := by
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 3 13 0 2 0 2 10,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 13 0 2 2 2 8,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 13 0 2 4 1 7,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 13 0 2 5 1 6,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 13 0 2 6 1 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 13 0 2 7 1 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 13 0 2 8 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 13 0 2 9 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 13 0 2 10 1 1]
  rw [MellinOddKKTwist29Charge3Depth13Band2NormShell2Spin0.measured,
    MellinOddKKTwist29Charge3Depth13Band2NormShell2Spin2.measured,
    MellinOddKKTwist29Charge3Depth13Band2NormShell2Spin4.measured,
    MellinOddKKTwist29Charge3Depth13Band2NormShell2Spin5.measured,
    MellinOddKKTwist29Charge3Depth13Band2NormShell2Spin6.measured,
    MellinOddKKTwist29Charge3Depth13Band2NormShell2Spin7.measured,
    MellinOddKKTwist29Charge3Depth13Band2NormShell2Spin8.measured,
    MellinOddKKTwist29Charge3Depth13Band2NormShell2Spin9.measured,
    MellinOddKKTwist29Charge3Depth13Band2NormShell2Spin10.measured,
    MellinOddKKTwist29Charge3Depth13Band2NormShell2Spin11.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth13Band2NormShell2
