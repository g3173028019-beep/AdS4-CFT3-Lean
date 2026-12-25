import AdS4CFT3.MellinOddKKSixthMeshPointJoin
/-! # Sixth-shell q=6, J=0: regular charges 14 through 17
Fresh four-leg and lower-primary equations, with the two archived physical
charges reused as explicit point inputs rather than evaluated again. -/
namespace AdS4CFT3.MellinOddKKSixthR6Charges12
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (interval meshPoint concatenate)
open MellinOddKKSixthMeshPointJoin (singleton)
set_option maxHeartbeats 150000000
set_option maxRecDepth 180000
private theorem x12 : meshPoint table 6 0 12 := by decide +kernel
private theorem x13 : meshPoint table 6 0 13 := by decide +kernel
private theorem x14 : meshPoint table 6 0 14 := by decide +kernel
private theorem x15 : meshPoint table 6 0 15 := by decide +kernel
theorem checked (a : meshPoint table 6 0 1) (b : meshPoint table 6 0 45) : interval table 6 0 12 4 :=
  (concatenate (singleton x12) (concatenate (singleton x13) (concatenate (singleton x14) (singleton x15))))
end AdS4CFT3.MellinOddKKSixthR6Charges12
