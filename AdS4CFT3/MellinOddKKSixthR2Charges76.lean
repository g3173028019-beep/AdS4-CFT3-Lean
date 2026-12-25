import AdS4CFT3.MellinOddKKSixthMeshPointJoin
/-! # Sixth-shell q=2, J=8: regular charges 78 through 81
Fresh four-leg and lower-primary equations, with the two archived physical
charges reused as explicit point inputs rather than evaluated again. -/
namespace AdS4CFT3.MellinOddKKSixthR2Charges76
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (interval meshPoint concatenate)
open MellinOddKKSixthMeshPointJoin (singleton)
set_option maxHeartbeats 150000000
set_option maxRecDepth 180000
private theorem x76 : meshPoint table 2 4 76 := by decide +kernel
private theorem x77 : meshPoint table 2 4 77 := by decide +kernel
private theorem x78 : meshPoint table 2 4 78 := by decide +kernel
private theorem x79 : meshPoint table 2 4 79 := by decide +kernel
theorem checked (a : meshPoint table 2 4 1) (b : meshPoint table 2 4 45) : interval table 2 4 76 4 :=
  (concatenate (singleton x76) (concatenate (singleton x77) (concatenate (singleton x78) (singleton x79))))
end AdS4CFT3.MellinOddKKSixthR2Charges76
