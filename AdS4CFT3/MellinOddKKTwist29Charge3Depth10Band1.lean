import AdS4CFT3.MellinOddKKTwist29Charge3Depth10Band1Spin0
import AdS4CFT3.MellinOddKKTwist29Charge3Depth10Band1Spin2
import AdS4CFT3.MellinOddKKTwist29Charge3Depth10Band1Spin4
import AdS4CFT3.MellinOddKKTwist29Charge3Depth10Band1Spin5
import AdS4CFT3.MellinOddKKTwist29Charge3Depth10Band1Spin6
import AdS4CFT3.MellinOddKKTwist29Charge3Depth10Band1Spin7
import AdS4CFT3.MellinOddKKTwist29Charge3Depth10Band1Spin8
import AdS4CFT3.MellinOddKKTwist29Charge3Depth10Band1Spin9
import AdS4CFT3.MellinOddKKTwist29NormalizedP3ArchivedConversionBridge
import AdS4CFT3.MellinOddKKNormalizedCandidateBandBridge
/-! Original absolute τ29 radial band, via new independently measured normalized ancestor pieces and the precise historical candidate conversion. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth10Band1
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKTwist29SourceGrid (next3)
open MellinOddKKClosedRadialBands (band)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem normalized_measured : MellinOddKKNormalizedTrialRows.band grid 3 10 3 1 1=14631989726418388511865539537574725/4519751660832912011576201353651336249344 := by
  simp only [MellinOddKKNormalizedTrialRows.band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 3 10 3 1 0 2 8,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 10 3 1 2 2 6,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 10 3 1 4 1 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 10 3 1 5 1 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 10 3 1 6 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 10 3 1 7 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 10 3 1 8 1 1]
  rw [MellinOddKKTwist29Charge3Depth10Band1Spin0.measured,
    MellinOddKKTwist29Charge3Depth10Band1Spin2.measured,
    MellinOddKKTwist29Charge3Depth10Band1Spin4.measured,
    MellinOddKKTwist29Charge3Depth10Band1Spin5.measured,
    MellinOddKKTwist29Charge3Depth10Band1Spin6.measured,
    MellinOddKKTwist29Charge3Depth10Band1Spin7.measured,
    MellinOddKKTwist29Charge3Depth10Band1Spin8.measured,
    MellinOddKKTwist29Charge3Depth10Band1Spin9.measured] <;> norm_num
theorem measured (C:MellinOddKKTwist29NormalizedP3ArchivedConversionBridge.SavedConversion) : band next3 3 10 3 1 1=14631989726418388511865539537574725/31192451616681408773018688017153787307229184 := by
  apply MellinOddKKNormalizedCandidateBandBridge.absolute_band next3 grid 3 10 3 1 1 (by norm_num)
  · intro i j hi hj
    apply C
    omega
  · rw [normalized_measured]
    decide +kernel
#print axioms normalized_measured
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth10Band1
