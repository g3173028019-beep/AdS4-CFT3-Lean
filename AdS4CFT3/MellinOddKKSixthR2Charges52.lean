import AdS4CFT3.MellinOddKKSixthMeshPointJoin
/-! # Sixth-shell q=2, J=8: regular charges 54 through 57
Fresh four-leg and lower-primary equations, with the two archived physical
charges reused as explicit point inputs rather than evaluated again. -/
namespace AdS4CFT3.MellinOddKKSixthR2Charges52
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (interval meshPoint concatenate)
open MellinOddKKSixthMeshPointJoin (singleton)
set_option maxHeartbeats 150000000
set_option maxRecDepth 180000
private theorem x52 : meshPoint table 2 4 52 := by decide +kernel
private theorem x53 : meshPoint table 2 4 53 := by decide +kernel
private theorem x54 : meshPoint table 2 4 54 := by decide +kernel
private theorem x55 : meshPoint table 2 4 55 := by decide +kernel
theorem checked (a : meshPoint table 2 4 1) (b : meshPoint table 2 4 45) : interval table 2 4 52 4 :=
  (concatenate (singleton x52) (concatenate (singleton x53) (concatenate (singleton x54) (singleton x55))))
end AdS4CFT3.MellinOddKKSixthR2Charges52
