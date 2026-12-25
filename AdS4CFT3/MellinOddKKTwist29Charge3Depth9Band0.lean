import AdS4CFT3.MellinOddKKTwist29Charge3Depth9Band0Spin0
import AdS4CFT3.MellinOddKKTwist29Charge3Depth9Band0Spin2
import AdS4CFT3.MellinOddKKTwist29Charge3Depth9Band0Spin4
import AdS4CFT3.MellinOddKKTwist29Charge3Depth9Band0Spin5
import AdS4CFT3.MellinOddKKTwist29Charge3Depth9Band0Spin6
import AdS4CFT3.MellinOddKKTwist29Charge3Depth9Band0Spin7
import AdS4CFT3.MellinOddKKTwist29Charge3Depth9Band0Spin8
import AdS4CFT3.MellinOddKKTwist29Charge3Depth9Band0Spin9
import AdS4CFT3.MellinOddKKTwist29NormalizedP3ArchivedConversionBridge
import AdS4CFT3.MellinOddKKNormalizedCandidateBandBridge
/-! Original absolute τ29 radial band, via new independently measured normalized ancestor pieces and the precise historical candidate conversion. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth9Band0
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKTwist29SourceGrid (next3)
open MellinOddKKClosedRadialBands (band)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem normalized_measured : MellinOddKKNormalizedTrialRows.band grid 3 9 4 0 1=136431779508546098462158702007615/29192257716141088652857166862647033856 := by
  simp only [MellinOddKKNormalizedTrialRows.band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 3 9 4 0 0 2 8,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 9 4 0 2 2 6,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 9 4 0 4 1 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 9 4 0 5 1 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 9 4 0 6 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 9 4 0 7 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 9 4 0 8 1 1]
  rw [MellinOddKKTwist29Charge3Depth9Band0Spin0.measured,
    MellinOddKKTwist29Charge3Depth9Band0Spin2.measured,
    MellinOddKKTwist29Charge3Depth9Band0Spin4.measured,
    MellinOddKKTwist29Charge3Depth9Band0Spin5.measured,
    MellinOddKKTwist29Charge3Depth9Band0Spin6.measured,
    MellinOddKKTwist29Charge3Depth9Band0Spin7.measured,
    MellinOddKKTwist29Charge3Depth9Band0Spin8.measured,
    MellinOddKKTwist29Charge3Depth9Band0Spin9.measured] <;> norm_num
theorem measured (C:MellinOddKKTwist29NormalizedP3ArchivedConversionBridge.SavedConversion) : band next3 3 9 4 0 1=27286355901709219692431740401523/710939068186470855225497162784131904438272 := by
  apply MellinOddKKNormalizedCandidateBandBridge.absolute_band next3 grid 3 9 4 0 1 (by norm_num)
  · intro i j hi hj
    apply C
    omega
  · rw [normalized_measured]
    decide +kernel
#print axioms normalized_measured
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth9Band0
