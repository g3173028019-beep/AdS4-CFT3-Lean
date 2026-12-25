import AdS4CFT3.MellinOddKKSixthMeshPointJoin
import AdS4CFT3.MellinOddKKSixthSpinEightFirstCell
/-! # Sixth-shell q=2, J=8: regular charges 2 through 5
Fresh four-leg and lower-primary equations, with the two archived physical
charges reused as explicit point inputs rather than evaluated again. -/
namespace AdS4CFT3.MellinOddKKSixthR2Charges0
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (interval meshPoint concatenate)
open MellinOddKKSixthMeshPointJoin (singleton)
set_option maxHeartbeats 150000000
set_option maxRecDepth 180000
private theorem x0 : meshPoint table 2 4 0 := MellinOddKKPackedSixthReplay.point MellinOddKKSixthSpinEightFirstCell.checked
private theorem x2 : meshPoint table 2 4 2 := by decide +kernel
private theorem x3 : meshPoint table 2 4 3 := by decide +kernel
theorem checked (a : meshPoint table 2 4 1) (b : meshPoint table 2 4 45) : interval table 2 4 0 4 :=
  (concatenate (singleton x0) (concatenate (singleton a) (concatenate (singleton x2) (singleton x3))))
end AdS4CFT3.MellinOddKKSixthR2Charges0
