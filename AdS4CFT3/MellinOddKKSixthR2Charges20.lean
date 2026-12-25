import AdS4CFT3.MellinOddKKSixthMeshPointJoin
/-! # Sixth-shell q=2, J=8: regular charges 22 through 25
Fresh four-leg and lower-primary equations, with the two archived physical
charges reused as explicit point inputs rather than evaluated again. -/
namespace AdS4CFT3.MellinOddKKSixthR2Charges20
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (interval meshPoint concatenate)
open MellinOddKKSixthMeshPointJoin (singleton)
set_option maxHeartbeats 150000000
set_option maxRecDepth 180000
private theorem x20 : meshPoint table 2 4 20 := by decide +kernel
private theorem x21 : meshPoint table 2 4 21 := by decide +kernel
private theorem x22 : meshPoint table 2 4 22 := by decide +kernel
private theorem x23 : meshPoint table 2 4 23 := by decide +kernel
theorem checked (a : meshPoint table 2 4 1) (b : meshPoint table 2 4 45) : interval table 2 4 20 4 :=
  (concatenate (singleton x20) (concatenate (singleton x21) (concatenate (singleton x22) (singleton x23))))
end AdS4CFT3.MellinOddKKSixthR2Charges20
