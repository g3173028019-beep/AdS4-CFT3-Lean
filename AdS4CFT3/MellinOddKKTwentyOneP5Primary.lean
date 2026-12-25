import AdS4CFT3.MellinOddKKPrimarySourceEdge
/-! New charge-5 spin-16 primary source, including all lower angular descendants. -/
namespace AdS4CFT3.MellinOddKKTwentyOneP5Primary
open MellinOddKKTwentyOneSourceGrid (grid5 row5)
set_option maxHeartbeats 40000000
set_option maxRecDepth 130000
theorem measured : MellinOddKKHigherRowCertificate.trial grid5 5 0 8=row5 0:=by
  rw [MellinOddKKPrimarySourceEdge.actual]
  decide +kernel
end AdS4CFT3.MellinOddKKTwentyOneP5Primary
