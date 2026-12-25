import AdS4CFT3.MellinOddKKCompactDegreeCircuit
/-!
# Universal fifth-diagonal primary at q=1, physical spin 8

The factored symbolic pole ledger supplies 66 as the numerator cap.
The 67 exact contiguous charge evaluations below are necessary for
this degree bound. Each short group is reduced separately to bound
kernel memory; the groups are joined with no overlapping checkpoints.
-/
namespace AdS4CFT3.MellinOddKKFifthSpinEightResidual
open MellinOddKKCertifiedRowPrefix (meshPoint interval concatenate to_replays)
open MellinOddKKFifthPrefixGeometry (Ledger local_equation)
open MellinOddKKTriangularReplay (cell)
open MellinOddKKFifthTriangle (table)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKHigherRowCertificate (Replays)
set_option maxHeartbeats 40000000
set_option maxRecDepth 120000

theorem budget:(MellinOddKKCompactDegreeCircuit.residual MellinOddKKFifthTriangle.model 1 4).cap=66 ∧
    MellinChargeRayCertificate.boundary (MellinOddKKCompactDegreeCircuit.residual MellinOddKKFifthTriangle.model 1 4)≤1:=by
  constructor <;> decide +kernel
private theorem b0:interval table 1 4 0 2:=by decide +kernel
private theorem b2:interval table 1 4 2 2:=by decide +kernel
private theorem b4:interval table 1 4 4 2:=by decide +kernel
private theorem b6:interval table 1 4 6 2:=by decide +kernel
private theorem b8:interval table 1 4 8 2:=by decide +kernel
private theorem b10:interval table 1 4 10 2:=by decide +kernel
private theorem b12:interval table 1 4 12 2:=by decide +kernel
private theorem b14:interval table 1 4 14 2:=by decide +kernel
private theorem b16:interval table 1 4 16 2:=by decide +kernel
private theorem b18:interval table 1 4 18 2:=by decide +kernel
private theorem b20:interval table 1 4 20 2:=by decide +kernel
private theorem b22:interval table 1 4 22 2:=by decide +kernel
private theorem b24:interval table 1 4 24 2:=by decide +kernel
private theorem b26:interval table 1 4 26 2:=by decide +kernel
private theorem b28:interval table 1 4 28 2:=by decide +kernel
private theorem b30:interval table 1 4 30 2:=by decide +kernel
private theorem b32:interval table 1 4 32 2:=by decide +kernel
private theorem b34:interval table 1 4 34 2:=by decide +kernel
private theorem b36:interval table 1 4 36 2:=by decide +kernel
private theorem b38:interval table 1 4 38 2:=by decide +kernel
private theorem b40:interval table 1 4 40 2:=by decide +kernel
private theorem b42:interval table 1 4 42 2:=by decide +kernel
private theorem b44:interval table 1 4 44 2:=by decide +kernel
private theorem b46:interval table 1 4 46 2:=by decide +kernel
private theorem b48:interval table 1 4 48 2:=by decide +kernel
private theorem b50:interval table 1 4 50 2:=by decide +kernel
private theorem b52:interval table 1 4 52 2:=by decide +kernel
private theorem b54:interval table 1 4 54 2:=by decide +kernel
private theorem b56:interval table 1 4 56 2:=by decide +kernel
private theorem b58:interval table 1 4 58 2:=by decide +kernel
private theorem b60:interval table 1 4 60 2:=by decide +kernel
private theorem b62:interval table 1 4 62 2:=by decide +kernel
private theorem b64:interval table 1 4 64 2:=by decide +kernel
private theorem b66:interval table 1 4 66 1:=by decide +kernel

theorem mesh:Replays table 1 4 67:=to_replays (concatenate b0 (concatenate b2 (concatenate b4 (concatenate b6 (concatenate b8 (concatenate b10 (concatenate b12 (concatenate b14 (concatenate b16 (concatenate b18 (concatenate b20 (concatenate b22 (concatenate b24 (concatenate b26 (concatenate b28 (concatenate b30 (concatenate b32 (concatenate b34 (concatenate b36 (concatenate b38 (concatenate b40 (concatenate b42 (concatenate b44 (concatenate b46 (concatenate b48 (concatenate b50 (concatenate b52 (concatenate b54 (concatenate b56 (concatenate b58 (concatenate b60 (concatenate b62 (concatenate b64 b66)))))))))))))))))))))))))))))))))

theorem edge {p:ℚ} (hp:1<p):cell p (table p) 1 4=table p 1 4 :=
  MellinOddKKCompactDegreeCircuit.certified MellinOddKKFifthTriangle.model table MellinOddKKFifthTriangle.valuation
    1 4 67 budget.2 (budget.1.trans_lt (by decide)) mesh hp

#print axioms edge
end AdS4CFT3.MellinOddKKFifthSpinEightResidual
