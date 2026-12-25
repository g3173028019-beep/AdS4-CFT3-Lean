import AdS4CFT3.MellinOddKKSixthMeshPointJoin
/-! # Sixth-shell q=5, J=2: regular charges 38 through 41
Fresh four-leg and lower-primary equations, with the two archived physical
charges reused as explicit point inputs rather than evaluated again. -/
namespace AdS4CFT3.MellinOddKKSixthR5Charges36
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (interval meshPoint concatenate)
open MellinOddKKSixthMeshPointJoin (singleton)
set_option maxHeartbeats 150000000
set_option maxRecDepth 180000
private theorem x36 : meshPoint table 5 1 36 := by decide +kernel
private theorem x37 : meshPoint table 5 1 37 := by decide +kernel
private theorem x38 : meshPoint table 5 1 38 := by decide +kernel
private theorem x39 : meshPoint table 5 1 39 := by decide +kernel
theorem checked (a : meshPoint table 5 1 1) (b : meshPoint table 5 1 45) : interval table 5 1 36 4 :=
  (concatenate (singleton x36) (concatenate (singleton x37) (concatenate (singleton x38) (singleton x39))))
end AdS4CFT3.MellinOddKKSixthR5Charges36
