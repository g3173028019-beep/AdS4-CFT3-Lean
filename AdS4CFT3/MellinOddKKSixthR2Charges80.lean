import AdS4CFT3.MellinOddKKSixthMeshPointJoin
/-! # Sixth-shell q=2, J=8: regular charges 82 through 85
Fresh four-leg and lower-primary equations, with the two archived physical
charges reused as explicit point inputs rather than evaluated again. -/
namespace AdS4CFT3.MellinOddKKSixthR2Charges80
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (interval meshPoint concatenate)
open MellinOddKKSixthMeshPointJoin (singleton)
set_option maxHeartbeats 150000000
set_option maxRecDepth 180000
private theorem x80 : meshPoint table 2 4 80 := by decide +kernel
private theorem x81 : meshPoint table 2 4 81 := by decide +kernel
private theorem x82 : meshPoint table 2 4 82 := by decide +kernel
private theorem x83 : meshPoint table 2 4 83 := by decide +kernel
theorem checked (a : meshPoint table 2 4 1) (b : meshPoint table 2 4 45) : interval table 2 4 80 4 :=
  (concatenate (singleton x80) (concatenate (singleton x81) (concatenate (singleton x82) (singleton x83))))
end AdS4CFT3.MellinOddKKSixthR2Charges80
