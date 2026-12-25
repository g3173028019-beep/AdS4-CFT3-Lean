import AdS4CFT3.MellinOddKKFourthReplayIntervals
/-!
# Quartic diagonal, radial level 1 and physical spin 6
Exactly 54 contiguous physical charge nodes discharge this polynomial residual.
Each short band is a separate kernel reduction, not a further test.
-/
namespace AdS4CFT3.MellinOddKKFourthSpinSixReplay
open MellinOddKKFourthReplayIntervals (band append complete)
open MellinOddKKHigherRowCertificate (Replays)
open MellinOddKKFourthTriangle (table)
set_option maxHeartbeats 10000000
set_option maxRecDepth 120000

private theorem b0:band 1 3 0 3:=by decide +kernel
private theorem b3:band 1 3 3 3:=by decide +kernel
private theorem b6:band 1 3 6 3:=by decide +kernel
private theorem b9:band 1 3 9 3:=by decide +kernel
private theorem b12:band 1 3 12 3:=by decide +kernel
private theorem b15:band 1 3 15 3:=by decide +kernel
private theorem b18:band 1 3 18 3:=by decide +kernel
private theorem b21:band 1 3 21 3:=by decide +kernel
private theorem b24:band 1 3 24 3:=by decide +kernel
private theorem b27:band 1 3 27 3:=by decide +kernel
private theorem b30:band 1 3 30 3:=by decide +kernel
private theorem b33:band 1 3 33 3:=by decide +kernel
private theorem b36:band 1 3 36 3:=by decide +kernel
private theorem b39:band 1 3 39 3:=by decide +kernel
private theorem b42:band 1 3 42 3:=by decide +kernel
private theorem b45:band 1 3 45 3:=by decide +kernel
private theorem b48:band 1 3 48 3:=by decide +kernel
private theorem b51:band 1 3 51 3:=by decide +kernel

theorem checked:Replays table 1 3 54:=complete (append b0 (append b3 (append b6 (append b9 (append b12 (append b15 (append b18 (append b21 (append b24 (append b27 (append b30 (append b33 (append b36 (append b39 (append b42 (append b45 (append b48 b51)))))))))))))))))
end AdS4CFT3.MellinOddKKFourthSpinSixReplay
