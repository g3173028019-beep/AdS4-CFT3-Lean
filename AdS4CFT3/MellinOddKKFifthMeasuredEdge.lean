import AdS4CFT3.MellinOddKKFifthEdgeForecast
import AdS4CFT3.MellinOddKKFifthPhysicalSlice
/-!
# Finite, measured fifth curvature at the first physical charge

At p=3 the full twenty-one-cell primary reconstruction certifies the
fifth scalar, so the vertex-restored fifth difference is an actual CFT
number. The bulk optical derivative, by contrast, is a continuum
number. They are not asserted equal at this small charge.
-/
namespace AdS4CFT3.MellinOddKKFifthMeasuredEdge
open MellinOddKKFifthEdgeForecast (cft closed charge_specific)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKFifthTriangle (scalar)
open MellinOddKKChargeReadout (spectrum)

theorem first_shell:cft 0=closed 5 := by
  have o:oddCharge 0=3:=by norm_num [oddCharge]
  have cert:spectrum (oddCharge 0) 5 0=scalar (oddCharge 0):=by
    rw [o,MellinOddKKFifthPhysicalSlice.scalar_weight];norm_num [scalar]
  simpa only [Nat.cast_zero,zero_add] using charge_specific cert

theorem measured:cft 0=1668176384/6073353 := by
  rw [first_shell];norm_num [closed]

#print axioms first_shell
end AdS4CFT3.MellinOddKKFifthMeasuredEdge
