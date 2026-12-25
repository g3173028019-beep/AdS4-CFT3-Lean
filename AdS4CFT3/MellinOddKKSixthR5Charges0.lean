import AdS4CFT3.MellinOddKKSixthMeshPointJoin
/-! # Sixth-shell q=5, J=2: regular charges 2 through 5
Fresh four-leg and lower-primary equations, with the two archived physical
charges reused as explicit point inputs rather than evaluated again. -/
namespace AdS4CFT3.MellinOddKKSixthR5Charges0
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (interval meshPoint concatenate)
open MellinOddKKSixthMeshPointJoin (singleton)
set_option maxHeartbeats 150000000
set_option maxRecDepth 180000
private theorem x0 : meshPoint table 5 1 0 := by decide +kernel
private theorem x2 : meshPoint table 5 1 2 := by decide +kernel
private theorem x3 : meshPoint table 5 1 3 := by decide +kernel
theorem checked (a : meshPoint table 5 1 1) (b : meshPoint table 5 1 45) : interval table 5 1 0 4 :=
  (concatenate (singleton x0) (concatenate (singleton a) (concatenate (singleton x2) (singleton x3))))
end AdS4CFT3.MellinOddKKSixthR5Charges0
