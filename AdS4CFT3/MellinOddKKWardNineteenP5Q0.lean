import AdS4CFT3.MellinOddKKNineteenIntegerChargeGrid
/-!
# Twist-19 source subtraction at charge 5, starting radial level 0

Each equality evaluates its own ordered Barnes source and descendant
contraction. All normalized entries supplied as ancestors are imported;
the current diagonal is attached to the true spectrum only at the join.
-/
namespace AdS4CFT3.MellinOddKKWardNineteenP5Q0
open MellinOddKKNineteenIntegerChargeGrid
open MellinOddKKHigherRowCertificate (trial)
set_option maxHeartbeats 700000000
set_option maxRecDepth 280000
theorem radial0 : trial at5 5 0 7=at5 0 7 := by
  decide +kernel
theorem radial1 : trial at5 5 1 6=at5 1 6 := by
  decide +kernel
end AdS4CFT3.MellinOddKKWardNineteenP5Q0
