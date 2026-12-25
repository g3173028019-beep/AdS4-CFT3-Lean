import AdS4CFT3.MellinOddKKFourthSpinEightReplay
import AdS4CFT3.MellinOddKKFourthSpinSixReplay
import AdS4CFT3.MellinOddKKFourthSpinFourReplay
import AdS4CFT3.MellinOddKKFourthSpinTwoReplay
import AdS4CFT3.MellinOddKKFourthScalarReplay
/-!
# Sufficient exact charge evaluations for the spin-eight diagonal

Every count belongs to its own certified pole/degree bound; adding
more samples is unnecessary. Each proof reduces the integer angular
calculation and rational descendant subtraction in the Lean kernel.
-/
namespace AdS4CFT3.MellinOddKKFourthMeshReplay
open MellinOddKKHigherRowCertificate (Replays)
open MellinOddKKFourthTriangle (table)
set_option maxHeartbeats 70000000
set_option maxRecDepth 120000

theorem spinEight:Replays table 0 4 42:=MellinOddKKFourthSpinEightReplay.checked
theorem spinSix:Replays table 1 3 54:=MellinOddKKFourthSpinSixReplay.checked
theorem spinFour:Replays table 2 2 57:=MellinOddKKFourthSpinFourReplay.checked
theorem spinTwo:Replays table 3 1 56:=MellinOddKKFourthSpinTwoReplay.checked
theorem scalar:Replays table 4 0 55:=MellinOddKKFourthScalarReplay.checked
#print axioms scalar
end AdS4CFT3.MellinOddKKFourthMeshReplay
