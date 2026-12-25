import AdS4CFT3.MellinOddKKSixthMeshPointJoin
/-! # Sixth-shell q=3, J=6: regular charges 30 through 33
Fresh four-leg and lower-primary equations, with the two archived physical
charges reused as explicit point inputs rather than evaluated again. -/
namespace AdS4CFT3.MellinOddKKSixthR3Charges28
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (interval meshPoint concatenate)
open MellinOddKKSixthMeshPointJoin (singleton)
set_option maxHeartbeats 150000000
set_option maxRecDepth 180000
private theorem x28 : meshPoint table 3 3 28 := by decide +kernel
private theorem x29 : meshPoint table 3 3 29 := by decide +kernel
private theorem x30 : meshPoint table 3 3 30 := by decide +kernel
private theorem x31 : meshPoint table 3 3 31 := by decide +kernel
theorem checked (a : meshPoint table 3 3 1) (b : meshPoint table 3 3 45) : interval table 3 3 28 4 :=
  (concatenate (singleton x28) (concatenate (singleton x29) (concatenate (singleton x30) (singleton x31))))
end AdS4CFT3.MellinOddKKSixthR3Charges28
