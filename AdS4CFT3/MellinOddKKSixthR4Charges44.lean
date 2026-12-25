import AdS4CFT3.MellinOddKKSixthMeshPointJoin
/-! # Sixth-shell q=4, J=4: regular charges 46 through 49
Fresh four-leg and lower-primary equations, with the two archived physical
charges reused as explicit point inputs rather than evaluated again. -/
namespace AdS4CFT3.MellinOddKKSixthR4Charges44
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (interval meshPoint concatenate)
open MellinOddKKSixthMeshPointJoin (singleton)
set_option maxHeartbeats 150000000
set_option maxRecDepth 180000
private theorem x44 : meshPoint table 4 2 44 := by decide +kernel
private theorem x46 : meshPoint table 4 2 46 := by decide +kernel
private theorem x47 : meshPoint table 4 2 47 := by decide +kernel
theorem checked (a : meshPoint table 4 2 1) (b : meshPoint table 4 2 45) : interval table 4 2 44 4 :=
  (concatenate (singleton x44) (concatenate (singleton b) (concatenate (singleton x46) (singleton x47))))
end AdS4CFT3.MellinOddKKSixthR4Charges44
