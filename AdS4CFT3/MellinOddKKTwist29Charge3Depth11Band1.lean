import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band1Spin0
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band1Spin2
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band1Spin4
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band1Spin5
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band1Spin6
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band1Spin7
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band1Spin8
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band1Spin9
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band1Spin10
import AdS4CFT3.MellinOddKKTwist29NormalizedP3ArchivedConversionBridge
import AdS4CFT3.MellinOddKKNormalizedCandidateBandBridge
/-! Original absolute τ29 radial band, via new independently measured normalized ancestor pieces and the precise historical candidate conversion. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band1
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKTwist29SourceGrid (next3)
open MellinOddKKClosedRadialBands (band)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem normalized_measured : MellinOddKKNormalizedTrialRows.band grid 3 11 2 1 1=424842442018531987971005507867901625/559622061848488138217644172833796822925312 := by
  simp only [MellinOddKKNormalizedTrialRows.band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 3 11 2 1 0 2 9,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 2 1 2 2 7,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 2 1 4 1 6,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 2 1 5 1 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 2 1 6 1 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 2 1 7 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 2 1 8 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 2 1 9 1 1]
  rw [MellinOddKKTwist29Charge3Depth11Band1Spin0.measured,
    MellinOddKKTwist29Charge3Depth11Band1Spin2.measured,
    MellinOddKKTwist29Charge3Depth11Band1Spin4.measured,
    MellinOddKKTwist29Charge3Depth11Band1Spin5.measured,
    MellinOddKKTwist29Charge3Depth11Band1Spin6.measured,
    MellinOddKKTwist29Charge3Depth11Band1Spin7.measured,
    MellinOddKKTwist29Charge3Depth11Band1Spin8.measured,
    MellinOddKKTwist29Charge3Depth11Band1Spin9.measured,
    MellinOddKKTwist29Charge3Depth11Band1Spin10.measured] <;> norm_num
theorem measured (C:MellinOddKKTwist29NormalizedP3ArchivedConversionBridge.SavedConversion) : band next3 3 11 2 1 1=84968488403706397594201101573580325/42745211474711560170433016912395930754351104 := by
  apply MellinOddKKNormalizedCandidateBandBridge.absolute_band next3 grid 3 11 2 1 1 (by norm_num)
  · intro i j hi hj
    apply C
    omega
  · rw [normalized_measured]
    decide +kernel
#print axioms normalized_measured
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band1
