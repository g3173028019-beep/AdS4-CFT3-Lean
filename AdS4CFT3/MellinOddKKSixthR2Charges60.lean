import AdS4CFT3.MellinOddKKSixthMeshPointJoin
/-! # Sixth-shell q=2, J=8: regular charges 62 through 65
Fresh four-leg and lower-primary equations, with the two archived physical
charges reused as explicit point inputs rather than evaluated again. -/
namespace AdS4CFT3.MellinOddKKSixthR2Charges60
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (interval meshPoint concatenate)
open MellinOddKKSixthMeshPointJoin (singleton)
set_option maxHeartbeats 150000000
set_option maxRecDepth 180000
private theorem x60 : meshPoint table 2 4 60 := by decide +kernel
private theorem x61 : meshPoint table 2 4 61 := by decide +kernel
private theorem x62 : meshPoint table 2 4 62 := by decide +kernel
private theorem x63 : meshPoint table 2 4 63 := by decide +kernel
theorem checked (a : meshPoint table 2 4 1) (b : meshPoint table 2 4 45) : interval table 2 4 60 4 :=
  (concatenate (singleton x60) (concatenate (singleton x61) (concatenate (singleton x62) (singleton x63))))
end AdS4CFT3.MellinOddKKSixthR2Charges60
