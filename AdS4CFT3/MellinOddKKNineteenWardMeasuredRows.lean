import AdS4CFT3.MellinOddKKNineteenPrimaryFiveEndpoint
import AdS4CFT3.MellinOddKKNineteenPrimaryThreeEndpoint
/-! # Join the two independently measured physical scalar source diagonals. -/
namespace AdS4CFT3.MellinOddKKNineteenWardMeasuredRows
open MellinOddKKNineteenIntegerChargeGrid (at3 at5)
open MellinOddKKChargeReadout (spectrum)
export MellinOddKKNineteenPrimaryFiveEndpoint (source5 shell5)
export MellinOddKKNineteenPrimaryThreeEndpoint (source3 shell3)
theorem joint_residual
    (low3:∀i j,i+j≤7→spectrum 3 i j=at3 i j)
    (low5:∀i j,i+j≤6→spectrum 5 i j=MellinOddKKSixthTriangle.table 5 i j):
    spectrum 3 8 0+(350/221)*spectrum 5 7 0=75225888679690/129298902447:=by
  rw [MellinOddKKNineteenPrimaryThreeEndpoint.physical_scalar low3,
    MellinOddKKNineteenPrimaryFiveEndpoint.physical_scalar low5]
  norm_num
#print axioms joint_residual
end AdS4CFT3.MellinOddKKNineteenWardMeasuredRows
