import AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band4NormShell4
import AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band4NormShell5
import AdS4CFT3.MellinOddKKTwist29NormalizedP5GridConversion
/-! New original pending absolute τ29 band, independently checked
in its original normalized coordinates and transported back by the
exact candidate conversion. The absolute trace theorem is unchanged. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band4
open MellinOddKKTwist29SourceGrid (next5)
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKClosedRadialBands (band)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem normalized_measured : MellinOddKKNormalizedTrialRows.band grid 5 10 2 4 2=31561814082531690925906433555020612545649/989387541949144208829982753007082400200523776 := by
  simp only [MellinOddKKNormalizedTrialRows.band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKTwist29Charge5Depth10Band4NormShell4.measured,
    MellinOddKKTwist29Charge5Depth10Band4NormShell5.measured] <;> norm_num
theorem measured:band next5 5 10 2 4 2=13526491749656438968245614380723119662421/151143361186897703659398017951217137947649245184:=by
  apply MellinOddKKNormalizedCandidateBandBridge.absolute_band next5 grid 5 10 2 4 2 (by norm_num)
  · intro i j hi hj
    apply MellinOddKKTwist29NormalizedP5GridConversion.conversion
    omega
  · rw [normalized_measured]
    decide +kernel
#print axioms normalized_measured
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band4
