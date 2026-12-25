import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band0Spin0
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band0Spin2
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band0Spin4
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band0Spin5
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band0Spin6
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band0Spin7
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band0Spin8
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band0Spin9
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band0Spin10
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band0Spin11
import AdS4CFT3.MellinOddKKTwist29NormalizedP3ArchivedConversionBridge
import AdS4CFT3.MellinOddKKNormalizedCandidateBandBridge
/-! Original absolute τ29 radial band, via new independently measured normalized ancestor pieces and the precise historical candidate conversion. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band0
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKTwist29SourceGrid (next3)
open MellinOddKKClosedRadialBands (band)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem normalized_measured : MellinOddKKNormalizedTrialRows.band grid 3 11 2 0 1=2453734769799293543099488735534325/9817930909622598916099020576031523209216 := by
  simp only [MellinOddKKNormalizedTrialRows.band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 3 11 2 0 0 2 10,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 2 0 2 2 8,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 2 0 4 1 7,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 2 0 5 1 6,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 2 0 6 1 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 2 0 7 1 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 2 0 8 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 2 0 9 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 2 0 10 1 1]
  rw [MellinOddKKTwist29Charge3Depth11Band0Spin0.measured,
    MellinOddKKTwist29Charge3Depth11Band0Spin2.measured,
    MellinOddKKTwist29Charge3Depth11Band0Spin4.measured,
    MellinOddKKTwist29Charge3Depth11Band0Spin5.measured,
    MellinOddKKTwist29Charge3Depth11Band0Spin6.measured,
    MellinOddKKTwist29Charge3Depth11Band0Spin7.measured,
    MellinOddKKTwist29Charge3Depth11Band0Spin8.measured,
    MellinOddKKTwist29Charge3Depth11Band0Spin9.measured,
    MellinOddKKTwist29Charge3Depth11Band0Spin10.measured,
    MellinOddKKTwist29Charge3Depth11Band0Spin11.measured] <;> norm_num
theorem measured (C:MellinOddKKTwist29NormalizedP3ArchivedConversionBridge.SavedConversion) : band next3 3 11 2 0 1=1472240861879576125859693241320595/2249747972353240008970158784862943723913216 := by
  apply MellinOddKKNormalizedCandidateBandBridge.absolute_band next3 grid 3 11 2 0 1 (by norm_num)
  · intro i j hi hj
    apply C
    omega
  · rw [normalized_measured]
    decide +kernel
#print axioms normalized_measured
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band0
