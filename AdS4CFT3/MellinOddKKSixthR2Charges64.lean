import AdS4CFT3.MellinOddKKSixthMeshPointJoin
/-! # Sixth-shell q=2, J=8: regular charges 66 through 69
Fresh four-leg and lower-primary equations, with the two archived physical
charges reused as explicit point inputs rather than evaluated again. -/
namespace AdS4CFT3.MellinOddKKSixthR2Charges64
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (interval meshPoint concatenate)
open MellinOddKKSixthMeshPointJoin (singleton)
set_option maxHeartbeats 150000000
set_option maxRecDepth 180000
private theorem x64 : meshPoint table 2 4 64 := by decide +kernel
private theorem x65 : meshPoint table 2 4 65 := by decide +kernel
private theorem x66 : meshPoint table 2 4 66 := by decide +kernel
private theorem x67 : meshPoint table 2 4 67 := by decide +kernel
theorem checked (a : meshPoint table 2 4 1) (b : meshPoint table 2 4 45) : interval table 2 4 64 4 :=
  (concatenate (singleton x64) (concatenate (singleton x65) (concatenate (singleton x66) (singleton x67))))
end AdS4CFT3.MellinOddKKSixthR2Charges64
