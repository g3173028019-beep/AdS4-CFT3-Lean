import AdS4CFT3.MellinOddKKSixthMeshPointJoin
/-! # Sixth-shell q=2, J=8: regular charges 50 through 53
Fresh four-leg and lower-primary equations, with the two archived physical
charges reused as explicit point inputs rather than evaluated again. -/
namespace AdS4CFT3.MellinOddKKSixthR2Charges48
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (interval meshPoint concatenate)
open MellinOddKKSixthMeshPointJoin (singleton)
set_option maxHeartbeats 150000000
set_option maxRecDepth 180000
private theorem x48 : meshPoint table 2 4 48 := by decide +kernel
private theorem x49 : meshPoint table 2 4 49 := by decide +kernel
private theorem x50 : meshPoint table 2 4 50 := by decide +kernel
private theorem x51 : meshPoint table 2 4 51 := by decide +kernel
theorem checked (a : meshPoint table 2 4 1) (b : meshPoint table 2 4 45) : interval table 2 4 48 4 :=
  (concatenate (singleton x48) (concatenate (singleton x49) (concatenate (singleton x50) (singleton x51))))
end AdS4CFT3.MellinOddKKSixthR2Charges48
