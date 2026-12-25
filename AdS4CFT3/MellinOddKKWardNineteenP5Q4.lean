import AdS4CFT3.MellinOddKKNineteenIntegerChargeGrid
/-!
# Twist-19 source subtraction at charge 5, starting radial level 4

Each equality evaluates its own ordered Barnes source and descendant
contraction. All normalized entries supplied as ancestors are imported;
the current diagonal is attached to the true spectrum only at the join.
-/
namespace AdS4CFT3.MellinOddKKWardNineteenP5Q4
open MellinOddKKNineteenIntegerChargeGrid
open MellinOddKKHigherRowCertificate (trial)
set_option maxHeartbeats 700000000
set_option maxRecDepth 280000
theorem radial4 : trial at5 5 4 3=at5 4 3 := by
  decide +kernel
theorem radial5 : trial at5 5 5 2=at5 5 2 := by
  decide +kernel
end AdS4CFT3.MellinOddKKWardNineteenP5Q4
