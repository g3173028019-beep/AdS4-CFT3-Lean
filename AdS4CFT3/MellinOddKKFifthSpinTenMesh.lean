import AdS4CFT3.MellinOddKKFifthPrefixGeometry
/-!
# Universal fifth-diagonal primary at q=0, physical spin 10

The factored symbolic pole ledger supplies 53 as the numerator cap.
The 54 exact contiguous charge evaluations below are necessary for
this degree bound. Each short group is reduced separately to bound
kernel memory; the groups are joined with no overlapping checkpoints.
-/
namespace AdS4CFT3.MellinOddKKFifthSpinTenMesh
open MellinOddKKCertifiedRowPrefix (meshPoint interval concatenate to_replays)
open MellinOddKKFifthPrefixGeometry (Ledger local_equation)
open MellinOddKKTriangularReplay (cell)
open MellinOddKKFifthTriangle (table)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKHigherRowCertificate (Replays)
set_option maxHeartbeats 40000000
set_option maxRecDepth 120000

private theorem b0:interval table 0 5 0 3:=by decide +kernel
private theorem b3:interval table 0 5 3 3:=by decide +kernel
private theorem b6:interval table 0 5 6 3:=by decide +kernel
private theorem b9:interval table 0 5 9 3:=by decide +kernel
private theorem b12:interval table 0 5 12 3:=by decide +kernel
private theorem b15:interval table 0 5 15 3:=by decide +kernel
private theorem b18:interval table 0 5 18 3:=by decide +kernel
private theorem b21:interval table 0 5 21 3:=by decide +kernel
private theorem b24:interval table 0 5 24 3:=by decide +kernel
private theorem b27:interval table 0 5 27 3:=by decide +kernel
private theorem b30:interval table 0 5 30 3:=by decide +kernel
private theorem b33:interval table 0 5 33 3:=by decide +kernel
private theorem b36:interval table 0 5 36 3:=by decide +kernel
private theorem b39:interval table 0 5 39 3:=by decide +kernel
private theorem b42:interval table 0 5 42 3:=by decide +kernel
private theorem b45:interval table 0 5 45 3:=by decide +kernel
private theorem b48:interval table 0 5 48 3:=by decide +kernel
private theorem b51:interval table 0 5 51 3:=by decide +kernel

theorem mesh:Replays table 0 5 54:=to_replays (concatenate b0 (concatenate b3 (concatenate b6 (concatenate b9 (concatenate b12 (concatenate b15 (concatenate b18 (concatenate b21 (concatenate b24 (concatenate b27 (concatenate b30 (concatenate b33 (concatenate b36 (concatenate b39 (concatenate b42 (concatenate b45 (concatenate b48 b51)))))))))))))))))

#print axioms mesh
end AdS4CFT3.MellinOddKKFifthSpinTenMesh
