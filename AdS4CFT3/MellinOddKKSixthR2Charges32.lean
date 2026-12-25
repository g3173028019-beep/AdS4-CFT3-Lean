import AdS4CFT3.MellinOddKKSixthMeshPointJoin
/-! # Sixth-shell q=2, J=8: regular charges 34 through 37
Fresh four-leg and lower-primary equations, with the two archived physical
charges reused as explicit point inputs rather than evaluated again. -/
namespace AdS4CFT3.MellinOddKKSixthR2Charges32
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (interval meshPoint concatenate)
open MellinOddKKSixthMeshPointJoin (singleton)
set_option maxHeartbeats 150000000
set_option maxRecDepth 180000
private theorem x32 : meshPoint table 2 4 32 := by decide +kernel
private theorem x33 : meshPoint table 2 4 33 := by decide +kernel
private theorem x34 : meshPoint table 2 4 34 := by decide +kernel
private theorem x35 : meshPoint table 2 4 35 := by decide +kernel
theorem checked (a : meshPoint table 2 4 1) (b : meshPoint table 2 4 45) : interval table 2 4 32 4 :=
  (concatenate (singleton x32) (concatenate (singleton x33) (concatenate (singleton x34) (singleton x35))))
end AdS4CFT3.MellinOddKKSixthR2Charges32
