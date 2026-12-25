import AdS4CFT3.MellinOddKKNineteenIntegerChargeGrid
/-!
# Twist-19 source subtraction at charge 5, starting radial level 6

Each equality evaluates its own ordered Barnes source and descendant
contraction. All normalized entries supplied as ancestors are imported;
the current diagonal is attached to the true spectrum only at the join.
-/
namespace AdS4CFT3.MellinOddKKWardNineteenP5Q6
open MellinOddKKNineteenIntegerChargeGrid
open MellinOddKKHigherRowCertificate (trial)
set_option maxHeartbeats 700000000
set_option maxRecDepth 280000
theorem radial6 : trial at5 5 6 1=at5 6 1 := by
  decide +kernel
theorem radial7 : trial at5 5 7 0=at5 7 0 := by
  decide +kernel
end AdS4CFT3.MellinOddKKWardNineteenP5Q6
