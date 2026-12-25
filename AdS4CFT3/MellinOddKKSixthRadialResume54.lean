import AdS4CFT3.MellinOddKKSixthRadialFrontier
import AdS4CFT3.MellinOddKKSixthFirstRadialNodes0
import AdS4CFT3.MellinOddKKSixthFirstRadialNodes6
import AdS4CFT3.MellinOddKKSixthFirstRadialNodes12
import AdS4CFT3.MellinOddKKSixthFirstRadialNodes18
import AdS4CFT3.MellinOddKKSixthFirstRadialNodes24
import AdS4CFT3.MellinOddKKSixthFirstRadialNodes30
import AdS4CFT3.MellinOddKKSixthFirstRadialNodes36
import AdS4CFT3.MellinOddKKSixthFirstRadialNodes42
import AdS4CFT3.MellinOddKKSixthFirstRadialNodes48
/-! # Boundary between measured and outstanding q=1, J=10 equations
One must still check regular charges 56 through 81 (inclusive).
The checked segment alone does not imply an all-charge descendant match. -/
namespace AdS4CFT3.MellinOddKKSixthRadialResume54
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (interval concatenate)
open MellinOddKKChargeReadout (spectrum)
theorem measured : interval table 1 5 0 54 :=
  (concatenate MellinOddKKSixthFirstRadialNodes0.verified (concatenate MellinOddKKSixthFirstRadialNodes6.verified (concatenate MellinOddKKSixthFirstRadialNodes12.verified (concatenate MellinOddKKSixthFirstRadialNodes18.verified (concatenate MellinOddKKSixthFirstRadialNodes24.verified (concatenate MellinOddKKSixthFirstRadialNodes30.verified (concatenate MellinOddKKSixthFirstRadialNodes36.verified (concatenate MellinOddKKSixthFirstRadialNodes42.verified MellinOddKKSixthFirstRadialNodes48.verified))))))))
theorem remaining (h : interval table 1 5 54 26) {p : ℚ} (hp : 1 < p) :
    spectrum p 1 5 = MellinOddKKSixthTriangle.spin10 p :=
  MellinOddKKSixthRadialFrontier.resume 54 (by decide) measured h hp
#print axioms remaining
end AdS4CFT3.MellinOddKKSixthRadialResume54
