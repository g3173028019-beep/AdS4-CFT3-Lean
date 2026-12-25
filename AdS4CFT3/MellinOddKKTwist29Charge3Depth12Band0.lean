import AdS4CFT3.MellinOddKKTwist29Charge3Depth12Band0Spin0
import AdS4CFT3.MellinOddKKTwist29Charge3Depth12Band0Spin2
import AdS4CFT3.MellinOddKKTwist29Charge3Depth12Band0Spin4
import AdS4CFT3.MellinOddKKTwist29Charge3Depth12Band0Spin5
import AdS4CFT3.MellinOddKKTwist29Charge3Depth12Band0Spin6
import AdS4CFT3.MellinOddKKTwist29Charge3Depth12Band0Spin7
import AdS4CFT3.MellinOddKKTwist29Charge3Depth12Band0Spin8
import AdS4CFT3.MellinOddKKTwist29Charge3Depth12Band0Spin9
import AdS4CFT3.MellinOddKKTwist29Charge3Depth12Band0Spin10
import AdS4CFT3.MellinOddKKTwist29Charge3Depth12Band0Spin11
import AdS4CFT3.MellinOddKKTwist29Charge3Depth12Band0Spin12
import AdS4CFT3.MellinOddKKTwist29NormalizedP3ArchivedConversionBridge
import AdS4CFT3.MellinOddKKNormalizedCandidateBandBridge
/-! Original absolute τ29 radial band, via new independently measured normalized ancestor pieces and the precise historical candidate conversion. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth12Band0
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKTwist29SourceGrid (next3)
open MellinOddKKClosedRadialBands (band)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem normalized_measured : MellinOddKKNormalizedTrialRows.band grid 3 12 1 0 1=1548832632335066646229637805879350317403/26896155643198371604850423184809582858946478080 := by
  simp only [MellinOddKKNormalizedTrialRows.band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 3 12 1 0 0 2 11,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 1 0 2 2 9,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 1 0 4 1 8,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 1 0 5 1 7,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 1 0 6 1 6,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 1 0 7 1 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 1 0 8 1 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 1 0 9 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 1 0 10 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 1 0 11 1 1]
  rw [MellinOddKKTwist29Charge3Depth12Band0Spin0.measured,
    MellinOddKKTwist29Charge3Depth12Band0Spin2.measured,
    MellinOddKKTwist29Charge3Depth12Band0Spin4.measured,
    MellinOddKKTwist29Charge3Depth12Band0Spin5.measured,
    MellinOddKKTwist29Charge3Depth12Band0Spin6.measured,
    MellinOddKKTwist29Charge3Depth12Band0Spin7.measured,
    MellinOddKKTwist29Charge3Depth12Band0Spin8.measured,
    MellinOddKKTwist29Charge3Depth12Band0Spin9.measured,
    MellinOddKKTwist29Charge3Depth12Band0Spin10.measured,
    MellinOddKKTwist29Charge3Depth12Band0Spin11.measured,
    MellinOddKKTwist29Charge3Depth12Band0Spin12.measured] <;> norm_num
theorem measured (C:MellinOddKKTwist29NormalizedP3ArchivedConversionBridge.SavedConversion) : band next3 3 12 1 0 1=4646497897005199938688913417638050952209/1639384724918757888295644841740774574259594854400 := by
  apply MellinOddKKNormalizedCandidateBandBridge.absolute_band next3 grid 3 12 1 0 1 (by norm_num)
  · intro i j hi hj
    apply C
    omega
  · rw [normalized_measured]
    decide +kernel
#print axioms normalized_measured
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth12Band0
