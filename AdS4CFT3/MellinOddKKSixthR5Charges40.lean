import AdS4CFT3.MellinOddKKSixthMeshPointJoin
/-! # Sixth-shell q=5, J=2: regular charges 42 through 45
Fresh four-leg and lower-primary equations, with the two archived physical
charges reused as explicit point inputs rather than evaluated again. -/
namespace AdS4CFT3.MellinOddKKSixthR5Charges40
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (interval meshPoint concatenate)
open MellinOddKKSixthMeshPointJoin (singleton)
set_option maxHeartbeats 150000000
set_option maxRecDepth 180000
private theorem x40 : meshPoint table 5 1 40 := by decide +kernel
private theorem x41 : meshPoint table 5 1 41 := by decide +kernel
private theorem x42 : meshPoint table 5 1 42 := by decide +kernel
private theorem x43 : meshPoint table 5 1 43 := by decide +kernel
theorem checked (a : meshPoint table 5 1 1) (b : meshPoint table 5 1 45) : interval table 5 1 40 4 :=
  (concatenate (singleton x40) (concatenate (singleton x41) (concatenate (singleton x42) (singleton x43))))
end AdS4CFT3.MellinOddKKSixthR5Charges40
