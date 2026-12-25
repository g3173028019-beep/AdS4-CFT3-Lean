import AdS4CFT3.MellinOddKKPrimarySourceEdge
/-! New charge-3 spin-18 primary source, including all lower angular descendants. -/
namespace AdS4CFT3.MellinOddKKTwentyOneP3Primary
open MellinOddKKTwentyOneSourceGrid (grid3 row3)
set_option maxHeartbeats 40000000
set_option maxRecDepth 130000
theorem measured : MellinOddKKHigherRowCertificate.trial grid3 3 0 9=row3 0:=by
  rw [MellinOddKKPrimarySourceEdge.actual]
  decide +kernel
end AdS4CFT3.MellinOddKKTwentyOneP3Primary
