import AdS4CFT3.MellinOddKKSixthMeshPointJoin
/-! # Sixth-shell q=5, J=2: regular charges 34 through 37
Fresh four-leg and lower-primary equations, with the two archived physical
charges reused as explicit point inputs rather than evaluated again. -/
namespace AdS4CFT3.MellinOddKKSixthR5Charges32
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (interval meshPoint concatenate)
open MellinOddKKSixthMeshPointJoin (singleton)
set_option maxHeartbeats 150000000
set_option maxRecDepth 180000
private theorem x32 : meshPoint table 5 1 32 := by decide +kernel
private theorem x33 : meshPoint table 5 1 33 := by decide +kernel
private theorem x34 : meshPoint table 5 1 34 := by decide +kernel
private theorem x35 : meshPoint table 5 1 35 := by decide +kernel
theorem checked (a : meshPoint table 5 1 1) (b : meshPoint table 5 1 45) : interval table 5 1 32 4 :=
  (concatenate (singleton x32) (concatenate (singleton x33) (concatenate (singleton x34) (singleton x35))))
end AdS4CFT3.MellinOddKKSixthR5Charges32
