import AdS4CFT3.MellinOddKKNineteenIntegerChargeGrid
/-!
# Twist-19 source subtraction at charge 3, starting radial level 2

Each equality evaluates its own ordered Barnes source and descendant
contraction. All normalized entries supplied as ancestors are imported;
the current diagonal is attached to the true spectrum only at the join.
-/
namespace AdS4CFT3.MellinOddKKWardNineteenP3Q2
open MellinOddKKNineteenIntegerChargeGrid
open MellinOddKKHigherRowCertificate (trial)
set_option maxHeartbeats 700000000
set_option maxRecDepth 280000
theorem radial2 : trial at3 3 2 6=at3 2 6 := by
  decide +kernel
theorem radial3 : trial at3 3 3 5=at3 3 5 := by
  decide +kernel
end AdS4CFT3.MellinOddKKWardNineteenP3Q2
