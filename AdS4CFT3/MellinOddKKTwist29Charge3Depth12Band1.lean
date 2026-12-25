import AdS4CFT3.MellinOddKKTwist29Charge3Depth12Band1Spin0
import AdS4CFT3.MellinOddKKTwist29Charge3Depth12Band1Spin2
import AdS4CFT3.MellinOddKKTwist29Charge3Depth12Band1Spin4
import AdS4CFT3.MellinOddKKTwist29Charge3Depth12Band1Spin5
import AdS4CFT3.MellinOddKKTwist29Charge3Depth12Band1Spin6
import AdS4CFT3.MellinOddKKTwist29Charge3Depth12Band1Spin7
import AdS4CFT3.MellinOddKKTwist29Charge3Depth12Band1Spin8
import AdS4CFT3.MellinOddKKTwist29Charge3Depth12Band1Spin9
import AdS4CFT3.MellinOddKKTwist29Charge3Depth12Band1Spin10
import AdS4CFT3.MellinOddKKTwist29Charge3Depth12Band1Spin11
import AdS4CFT3.MellinOddKKTwist29NormalizedP3ArchivedConversionBridge
import AdS4CFT3.MellinOddKKNormalizedCandidateBandBridge
/-! Original absolute τ29 radial band, via new independently measured normalized ancestor pieces and the precise historical candidate conversion. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth12Band1
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKTwist29SourceGrid (next3)
open MellinOddKKClosedRadialBands (band)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem normalized_measured : MellinOddKKNormalizedTrialRows.band grid 3 12 1 1 1=7804008199477199122748764981493031541221665/44704053921877869998953604150604447653332770619392 := by
  simp only [MellinOddKKNormalizedTrialRows.band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 3 12 1 1 0 2 10,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 1 1 2 2 8,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 1 1 4 1 7,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 1 1 5 1 6,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 1 1 6 1 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 1 1 7 1 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 1 1 8 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 1 1 9 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 1 1 10 1 1]
  rw [MellinOddKKTwist29Charge3Depth12Band1Spin0.measured,
    MellinOddKKTwist29Charge3Depth12Band1Spin2.measured,
    MellinOddKKTwist29Charge3Depth12Band1Spin4.measured,
    MellinOddKKTwist29Charge3Depth12Band1Spin5.measured,
    MellinOddKKTwist29Charge3Depth12Band1Spin6.measured,
    MellinOddKKTwist29Charge3Depth12Band1Spin7.measured,
    MellinOddKKTwist29Charge3Depth12Band1Spin8.measured,
    MellinOddKKTwist29Charge3Depth12Band1Spin9.measured,
    MellinOddKKTwist29Charge3Depth12Band1Spin10.measured,
    MellinOddKKTwist29Charge3Depth12Band1Spin11.measured] <;> norm_num
theorem measured (C:MellinOddKKTwist29NormalizedP3ArchivedConversionBridge.SavedConversion) : band next3 3 12 1 1 1=1560801639895439824549752996298606308244333/181654568317471979678287661310392676178622052040704 := by
  apply MellinOddKKNormalizedCandidateBandBridge.absolute_band next3 grid 3 12 1 1 1 (by norm_num)
  · intro i j hi hj
    apply C
    omega
  · rw [normalized_measured]
    decide +kernel
#print axioms normalized_measured
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth12Band1
