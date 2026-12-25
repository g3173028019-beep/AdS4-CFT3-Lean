import AdS4CFT3.MellinOddKKFifthSpinTenMesh
import AdS4CFT3.MellinOddKKFifthSpinTenLedger
/-!
# Universal fifth-diagonal primary at q=0, physical spin 10

The factored symbolic pole ledger supplies 53 as the numerator cap.
The 54 exact contiguous charge evaluations below are necessary for
this degree bound. Each short group is reduced separately to bound
kernel memory; the groups are joined with no overlapping checkpoints.
-/
namespace AdS4CFT3.MellinOddKKFifthSpinTenRay
open MellinOddKKCertifiedRowPrefix (meshPoint interval concatenate to_replays)
open MellinOddKKFifthPrefixGeometry (Ledger local_equation)
open MellinOddKKTriangularReplay (cell)
open MellinOddKKFifthTriangle (table)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKHigherRowCertificate (Replays)
set_option maxHeartbeats 40000000
set_option maxRecDepth 120000

open MellinOddKKFifthSpinTenMesh (mesh)
open MellinOddKKFifthSpinTenLedger (budget)

theorem edge {p:ℚ} (hp:1<p):cell p (table p) 0 5=table p 0 5 :=
  MellinOddKKCompactDegreeCircuit.certified MellinOddKKFifthTriangle.model table MellinOddKKFifthTriangle.valuation
    0 5 54 budget.2 (budget.1.trans_lt (by decide)) mesh hp

theorem all_prefix {p:ℚ} (hp:1<p) (i j:ℕ) (d:i+j=5) (ri:i≤0):cell p (table p) i j=table p i j := by
  obtain rfl:i=0:=by omega
  obtain rfl:j=5:=by omega
  exact edge hp

theorem primary {p:ℚ} (hp:1<p):spectrum p 0 5=table p 0 5 :=
  MellinOddKKFifthPrefixGeometry.realized hp (R:=0) (all_prefix hp) (by decide) (by decide)

#print axioms primary
end AdS4CFT3.MellinOddKKFifthSpinTenRay
