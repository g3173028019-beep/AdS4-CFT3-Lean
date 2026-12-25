import AdS4CFT3.MellinOddKKSixthMeshPointJoin
/-! # Sixth-shell q=3, J=6: regular charges 58 through 61
Fresh four-leg and lower-primary equations, with the two archived physical
charges reused as explicit point inputs rather than evaluated again. -/
namespace AdS4CFT3.MellinOddKKSixthR3Charges56
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (interval meshPoint concatenate)
open MellinOddKKSixthMeshPointJoin (singleton)
set_option maxHeartbeats 150000000
set_option maxRecDepth 180000
private theorem x56 : meshPoint table 3 3 56 := by decide +kernel
private theorem x57 : meshPoint table 3 3 57 := by decide +kernel
private theorem x58 : meshPoint table 3 3 58 := by decide +kernel
private theorem x59 : meshPoint table 3 3 59 := by decide +kernel
theorem checked (a : meshPoint table 3 3 1) (b : meshPoint table 3 3 45) : interval table 3 3 56 4 :=
  (concatenate (singleton x56) (concatenate (singleton x57) (concatenate (singleton x58) (singleton x59))))
end AdS4CFT3.MellinOddKKSixthR3Charges56
