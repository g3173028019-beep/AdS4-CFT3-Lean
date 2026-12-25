import AdS4CFT3.MellinOddKKFourthReplayIntervals
/-!
# Quartic diagonal, radial level 4 and physical spin 0
Exactly 55 contiguous physical charge nodes discharge this polynomial residual.
Each short band is a separate kernel reduction, not a further test.
-/
namespace AdS4CFT3.MellinOddKKFourthScalarReplay
open MellinOddKKFourthReplayIntervals (band append complete)
open MellinOddKKHigherRowCertificate (Replays)
open MellinOddKKFourthTriangle (table)
set_option maxHeartbeats 10000000
set_option maxRecDepth 120000

private theorem b0:band 4 0 0 3:=by decide +kernel
private theorem b3:band 4 0 3 3:=by decide +kernel
private theorem b6:band 4 0 6 3:=by decide +kernel
private theorem b9:band 4 0 9 3:=by decide +kernel
private theorem b12:band 4 0 12 3:=by decide +kernel
private theorem b15:band 4 0 15 3:=by decide +kernel
private theorem b18:band 4 0 18 3:=by decide +kernel
private theorem b21:band 4 0 21 3:=by decide +kernel
private theorem b24:band 4 0 24 3:=by decide +kernel
private theorem b27:band 4 0 27 3:=by decide +kernel
private theorem b30:band 4 0 30 3:=by decide +kernel
private theorem b33:band 4 0 33 3:=by decide +kernel
private theorem b36:band 4 0 36 3:=by decide +kernel
private theorem b39:band 4 0 39 3:=by decide +kernel
private theorem b42:band 4 0 42 3:=by decide +kernel
private theorem b45:band 4 0 45 3:=by decide +kernel
private theorem b48:band 4 0 48 3:=by decide +kernel
private theorem b51:band 4 0 51 3:=by decide +kernel
private theorem b54:band 4 0 54 1:=by decide +kernel

theorem checked:Replays table 4 0 55:=complete (append b0 (append b3 (append b6 (append b9 (append b12 (append b15 (append b18 (append b21 (append b24 (append b27 (append b30 (append b33 (append b36 (append b39 (append b42 (append b45 (append b48 (append b51 b54))))))))))))))))))
end AdS4CFT3.MellinOddKKFourthScalarReplay
