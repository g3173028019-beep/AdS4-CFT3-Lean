import AdS4CFT3.MellinOddKKSixthMeshPointJoin
/-! # Sixth-shell q=5, J=2: regular charges 18 through 21
Fresh four-leg and lower-primary equations, with the two archived physical
charges reused as explicit point inputs rather than evaluated again. -/
namespace AdS4CFT3.MellinOddKKSixthR5Charges16
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (interval meshPoint concatenate)
open MellinOddKKSixthMeshPointJoin (singleton)
set_option maxHeartbeats 150000000
set_option maxRecDepth 180000
private theorem x16 : meshPoint table 5 1 16 := by decide +kernel
private theorem x17 : meshPoint table 5 1 17 := by decide +kernel
private theorem x18 : meshPoint table 5 1 18 := by decide +kernel
private theorem x19 : meshPoint table 5 1 19 := by decide +kernel
theorem checked (a : meshPoint table 5 1 1) (b : meshPoint table 5 1 45) : interval table 5 1 16 4 :=
  (concatenate (singleton x16) (concatenate (singleton x17) (concatenate (singleton x18) (singleton x19))))
end AdS4CFT3.MellinOddKKSixthR5Charges16
