import AdS4CFT3.MellinOddKKSixthMeshPointJoin
/-! # Sixth-shell q=2, J=8: regular charges 74 through 77
Fresh four-leg and lower-primary equations, with the two archived physical
charges reused as explicit point inputs rather than evaluated again. -/
namespace AdS4CFT3.MellinOddKKSixthR2Charges72
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (interval meshPoint concatenate)
open MellinOddKKSixthMeshPointJoin (singleton)
set_option maxHeartbeats 150000000
set_option maxRecDepth 180000
private theorem x72 : meshPoint table 2 4 72 := by decide +kernel
private theorem x73 : meshPoint table 2 4 73 := by decide +kernel
private theorem x74 : meshPoint table 2 4 74 := by decide +kernel
private theorem x75 : meshPoint table 2 4 75 := by decide +kernel
theorem checked (a : meshPoint table 2 4 1) (b : meshPoint table 2 4 45) : interval table 2 4 72 4 :=
  (concatenate (singleton x72) (concatenate (singleton x73) (concatenate (singleton x74) (singleton x75))))
end AdS4CFT3.MellinOddKKSixthR2Charges72
