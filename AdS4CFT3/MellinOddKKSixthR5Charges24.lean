import AdS4CFT3.MellinOddKKSixthMeshPointJoin
/-! # Sixth-shell q=5, J=2: regular charges 26 through 29
Fresh four-leg and lower-primary equations, with the two archived physical
charges reused as explicit point inputs rather than evaluated again. -/
namespace AdS4CFT3.MellinOddKKSixthR5Charges24
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (interval meshPoint concatenate)
open MellinOddKKSixthMeshPointJoin (singleton)
set_option maxHeartbeats 150000000
set_option maxRecDepth 180000
private theorem x24 : meshPoint table 5 1 24 := by decide +kernel
private theorem x25 : meshPoint table 5 1 25 := by decide +kernel
private theorem x26 : meshPoint table 5 1 26 := by decide +kernel
private theorem x27 : meshPoint table 5 1 27 := by decide +kernel
theorem checked (a : meshPoint table 5 1 1) (b : meshPoint table 5 1 45) : interval table 5 1 24 4 :=
  (concatenate (singleton x24) (concatenate (singleton x25) (concatenate (singleton x26) (singleton x27))))
end AdS4CFT3.MellinOddKKSixthR5Charges24
