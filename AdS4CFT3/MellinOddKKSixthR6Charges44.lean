import AdS4CFT3.MellinOddKKSixthMeshPointJoin
/-! # Sixth-shell q=6, J=0: regular charges 46 through 49
Fresh four-leg and lower-primary equations, with the two archived physical
charges reused as explicit point inputs rather than evaluated again. -/
namespace AdS4CFT3.MellinOddKKSixthR6Charges44
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (interval meshPoint concatenate)
open MellinOddKKSixthMeshPointJoin (singleton)
set_option maxHeartbeats 150000000
set_option maxRecDepth 180000
private theorem x44 : meshPoint table 6 0 44 := by decide +kernel
private theorem x46 : meshPoint table 6 0 46 := by decide +kernel
private theorem x47 : meshPoint table 6 0 47 := by decide +kernel
theorem checked (a : meshPoint table 6 0 1) (b : meshPoint table 6 0 45) : interval table 6 0 44 4 :=
  (concatenate (singleton x44) (concatenate (singleton b) (concatenate (singleton x46) (singleton x47))))
end AdS4CFT3.MellinOddKKSixthR6Charges44
