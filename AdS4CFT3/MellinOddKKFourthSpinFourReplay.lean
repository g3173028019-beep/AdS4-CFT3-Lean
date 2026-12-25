import AdS4CFT3.MellinOddKKFourthReplayIntervals
/-!
# Quartic diagonal, radial level 2 and physical spin 4
Exactly 57 contiguous physical charge nodes discharge this polynomial residual.
Each short band is a separate kernel reduction, not a further test.
-/
namespace AdS4CFT3.MellinOddKKFourthSpinFourReplay
open MellinOddKKFourthReplayIntervals (band append complete)
open MellinOddKKHigherRowCertificate (Replays)
open MellinOddKKFourthTriangle (table)
set_option maxHeartbeats 10000000
set_option maxRecDepth 120000

private theorem b0:band 2 2 0 3:=by decide +kernel
private theorem b3:band 2 2 3 3:=by decide +kernel
private theorem b6:band 2 2 6 3:=by decide +kernel
private theorem b9:band 2 2 9 3:=by decide +kernel
private theorem b12:band 2 2 12 3:=by decide +kernel
private theorem b15:band 2 2 15 3:=by decide +kernel
private theorem b18:band 2 2 18 3:=by decide +kernel
private theorem b21:band 2 2 21 3:=by decide +kernel
private theorem b24:band 2 2 24 3:=by decide +kernel
private theorem b27:band 2 2 27 3:=by decide +kernel
private theorem b30:band 2 2 30 3:=by decide +kernel
private theorem b33:band 2 2 33 3:=by decide +kernel
private theorem b36:band 2 2 36 3:=by decide +kernel
private theorem b39:band 2 2 39 3:=by decide +kernel
private theorem b42:band 2 2 42 3:=by decide +kernel
private theorem b45:band 2 2 45 3:=by decide +kernel
private theorem b48:band 2 2 48 3:=by decide +kernel
private theorem b51:band 2 2 51 3:=by decide +kernel
private theorem b54:band 2 2 54 3:=by decide +kernel

theorem checked:Replays table 2 2 57:=complete (append b0 (append b3 (append b6 (append b9 (append b12 (append b15 (append b18 (append b21 (append b24 (append b27 (append b30 (append b33 (append b36 (append b39 (append b42 (append b45 (append b48 (append b51 b54))))))))))))))))))
end AdS4CFT3.MellinOddKKFourthSpinFourReplay
