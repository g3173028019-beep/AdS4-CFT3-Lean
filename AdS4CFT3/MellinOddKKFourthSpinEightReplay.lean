import AdS4CFT3.MellinOddKKFourthReplayIntervals
/-!
# Quartic diagonal, radial level 0 and physical spin 8
Exactly 42 contiguous physical charge nodes discharge this polynomial residual.
Each short band is a separate kernel reduction, not a further test.
-/
namespace AdS4CFT3.MellinOddKKFourthSpinEightReplay
open MellinOddKKFourthReplayIntervals (band append complete)
open MellinOddKKHigherRowCertificate (Replays)
open MellinOddKKFourthTriangle (table)
set_option maxHeartbeats 10000000
set_option maxRecDepth 120000

private theorem b0:band 0 4 0 3:=by decide +kernel
private theorem b3:band 0 4 3 3:=by decide +kernel
private theorem b6:band 0 4 6 3:=by decide +kernel
private theorem b9:band 0 4 9 3:=by decide +kernel
private theorem b12:band 0 4 12 3:=by decide +kernel
private theorem b15:band 0 4 15 3:=by decide +kernel
private theorem b18:band 0 4 18 3:=by decide +kernel
private theorem b21:band 0 4 21 3:=by decide +kernel
private theorem b24:band 0 4 24 3:=by decide +kernel
private theorem b27:band 0 4 27 3:=by decide +kernel
private theorem b30:band 0 4 30 3:=by decide +kernel
private theorem b33:band 0 4 33 3:=by decide +kernel
private theorem b36:band 0 4 36 3:=by decide +kernel
private theorem b39:band 0 4 39 3:=by decide +kernel

theorem checked:Replays table 0 4 42:=complete (append b0 (append b3 (append b6 (append b9 (append b12 (append b15 (append b18 (append b21 (append b24 (append b27 (append b30 (append b33 (append b36 b39)))))))))))))
end AdS4CFT3.MellinOddKKFourthSpinEightReplay
