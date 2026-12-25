import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band2NormShell2Spin0
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band2NormShell2Spin2
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band2NormShell2Spin4
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band2NormShell2Spin5
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band2NormShell2Spin6
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band2NormShell2Spin7
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band2NormShell2Spin8
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band2NormShell2Spin9
/-! Exact original normalized single radial-shell glue. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band2NormShell2
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
theorem measured : strip grid 3 11 2 2 0 10=2812931176593815538445399135339337670775/2326409429443912786121878093089112837211553792 := by
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 3 11 2 2 0 2 8,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 2 2 2 2 6,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 2 2 4 1 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 2 2 5 1 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 2 2 6 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 2 2 7 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 2 2 8 1 1]
  rw [MellinOddKKTwist29Charge3Depth11Band2NormShell2Spin0.measured,
    MellinOddKKTwist29Charge3Depth11Band2NormShell2Spin2.measured,
    MellinOddKKTwist29Charge3Depth11Band2NormShell2Spin4.measured,
    MellinOddKKTwist29Charge3Depth11Band2NormShell2Spin5.measured,
    MellinOddKKTwist29Charge3Depth11Band2NormShell2Spin6.measured,
    MellinOddKKTwist29Charge3Depth11Band2NormShell2Spin7.measured,
    MellinOddKKTwist29Charge3Depth11Band2NormShell2Spin8.measured,
    MellinOddKKTwist29Charge3Depth11Band2NormShell2Spin9.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band2NormShell2
