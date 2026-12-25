import AdS4CFT3.MellinOddKKSixthMeshPointJoin
/-! # Sixth-shell q=5, J=2: regular charges 10 through 13
Fresh four-leg and lower-primary equations, with the two archived physical
charges reused as explicit point inputs rather than evaluated again. -/
namespace AdS4CFT3.MellinOddKKSixthR5Charges8
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (interval meshPoint concatenate)
open MellinOddKKSixthMeshPointJoin (singleton)
set_option maxHeartbeats 150000000
set_option maxRecDepth 180000
private theorem x8 : meshPoint table 5 1 8 := by decide +kernel
private theorem x9 : meshPoint table 5 1 9 := by decide +kernel
private theorem x10 : meshPoint table 5 1 10 := by decide +kernel
private theorem x11 : meshPoint table 5 1 11 := by decide +kernel
theorem checked (a : meshPoint table 5 1 1) (b : meshPoint table 5 1 45) : interval table 5 1 8 4 :=
  (concatenate (singleton x8) (concatenate (singleton x9) (concatenate (singleton x10) (singleton x11))))
end AdS4CFT3.MellinOddKKSixthR5Charges8
