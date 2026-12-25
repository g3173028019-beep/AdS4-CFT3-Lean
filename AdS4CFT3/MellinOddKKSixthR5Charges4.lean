import AdS4CFT3.MellinOddKKSixthMeshPointJoin
/-! # Sixth-shell q=5, J=2: regular charges 6 through 9
Fresh four-leg and lower-primary equations, with the two archived physical
charges reused as explicit point inputs rather than evaluated again. -/
namespace AdS4CFT3.MellinOddKKSixthR5Charges4
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (interval meshPoint concatenate)
open MellinOddKKSixthMeshPointJoin (singleton)
set_option maxHeartbeats 150000000
set_option maxRecDepth 180000
private theorem x4 : meshPoint table 5 1 4 := by decide +kernel
private theorem x5 : meshPoint table 5 1 5 := by decide +kernel
private theorem x6 : meshPoint table 5 1 6 := by decide +kernel
private theorem x7 : meshPoint table 5 1 7 := by decide +kernel
theorem checked (a : meshPoint table 5 1 1) (b : meshPoint table 5 1 45) : interval table 5 1 4 4 :=
  (concatenate (singleton x4) (concatenate (singleton x5) (concatenate (singleton x6) (singleton x7))))
end AdS4CFT3.MellinOddKKSixthR5Charges4
