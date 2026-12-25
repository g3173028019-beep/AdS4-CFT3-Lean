import AdS4CFT3.MellinOddKKSixthMeshPointJoin
/-! # Sixth-shell q=2, J=8: regular charges 70 through 73
Fresh four-leg and lower-primary equations, with the two archived physical
charges reused as explicit point inputs rather than evaluated again. -/
namespace AdS4CFT3.MellinOddKKSixthR2Charges68
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (interval meshPoint concatenate)
open MellinOddKKSixthMeshPointJoin (singleton)
set_option maxHeartbeats 150000000
set_option maxRecDepth 180000
private theorem x68 : meshPoint table 2 4 68 := by decide +kernel
private theorem x69 : meshPoint table 2 4 69 := by decide +kernel
private theorem x70 : meshPoint table 2 4 70 := by decide +kernel
private theorem x71 : meshPoint table 2 4 71 := by decide +kernel
theorem checked (a : meshPoint table 2 4 1) (b : meshPoint table 2 4 45) : interval table 2 4 68 4 :=
  (concatenate (singleton x68) (concatenate (singleton x69) (concatenate (singleton x70) (singleton x71))))
end AdS4CFT3.MellinOddKKSixthR2Charges68
