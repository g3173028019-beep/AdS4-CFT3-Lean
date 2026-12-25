import AdS4CFT3.MellinOddKKSixthMeshPointJoin
/-! # Sixth-shell q=6, J=0: regular charges 30 through 33
Fresh four-leg and lower-primary equations, with the two archived physical
charges reused as explicit point inputs rather than evaluated again. -/
namespace AdS4CFT3.MellinOddKKSixthR6Charges28
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (interval meshPoint concatenate)
open MellinOddKKSixthMeshPointJoin (singleton)
set_option maxHeartbeats 150000000
set_option maxRecDepth 180000
private theorem x28 : meshPoint table 6 0 28 := by decide +kernel
private theorem x29 : meshPoint table 6 0 29 := by decide +kernel
private theorem x30 : meshPoint table 6 0 30 := by decide +kernel
private theorem x31 : meshPoint table 6 0 31 := by decide +kernel
theorem checked (a : meshPoint table 6 0 1) (b : meshPoint table 6 0 45) : interval table 6 0 28 4 :=
  (concatenate (singleton x28) (concatenate (singleton x29) (concatenate (singleton x30) (singleton x31))))
end AdS4CFT3.MellinOddKKSixthR6Charges28
