import AdS4CFT3.MellinOddKKSixthMeshPointJoin
/-! # Sixth-shell q=6, J=0: regular charges 26 through 29
Fresh four-leg and lower-primary equations, with the two archived physical
charges reused as explicit point inputs rather than evaluated again. -/
namespace AdS4CFT3.MellinOddKKSixthR6Charges24
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (interval meshPoint concatenate)
open MellinOddKKSixthMeshPointJoin (singleton)
set_option maxHeartbeats 150000000
set_option maxRecDepth 180000
private theorem x24 : meshPoint table 6 0 24 := by decide +kernel
private theorem x25 : meshPoint table 6 0 25 := by decide +kernel
private theorem x26 : meshPoint table 6 0 26 := by decide +kernel
private theorem x27 : meshPoint table 6 0 27 := by decide +kernel
theorem checked (a : meshPoint table 6 0 1) (b : meshPoint table 6 0 45) : interval table 6 0 24 4 :=
  (concatenate (singleton x24) (concatenate (singleton x25) (concatenate (singleton x26) (singleton x27))))
end AdS4CFT3.MellinOddKKSixthR6Charges24
