import AdS4CFT3.MellinOddKKSixthMeshPointJoin
/-! # Sixth-shell q=2, J=8: regular charges 14 through 17
Fresh four-leg and lower-primary equations, with the two archived physical
charges reused as explicit point inputs rather than evaluated again. -/
namespace AdS4CFT3.MellinOddKKSixthR2Charges12
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (interval meshPoint concatenate)
open MellinOddKKSixthMeshPointJoin (singleton)
set_option maxHeartbeats 150000000
set_option maxRecDepth 180000
private theorem x12 : meshPoint table 2 4 12 := by decide +kernel
private theorem x13 : meshPoint table 2 4 13 := by decide +kernel
private theorem x14 : meshPoint table 2 4 14 := by decide +kernel
private theorem x15 : meshPoint table 2 4 15 := by decide +kernel
theorem checked (a : meshPoint table 2 4 1) (b : meshPoint table 2 4 45) : interval table 2 4 12 4 :=
  (concatenate (singleton x12) (concatenate (singleton x13) (concatenate (singleton x14) (singleton x15))))
end AdS4CFT3.MellinOddKKSixthR2Charges12
