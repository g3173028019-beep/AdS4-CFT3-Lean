import AdS4CFT3.MellinOddKKSixthMeshPointJoin
/-! # Sixth-shell q=2, J=8: regular charges 86 through 89
Fresh four-leg and lower-primary equations, with the two archived physical
charges reused as explicit point inputs rather than evaluated again. -/
namespace AdS4CFT3.MellinOddKKSixthR2Charges84
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (interval meshPoint concatenate)
open MellinOddKKSixthMeshPointJoin (singleton)
set_option maxHeartbeats 150000000
set_option maxRecDepth 180000
private theorem x84 : meshPoint table 2 4 84 := by decide +kernel
private theorem x85 : meshPoint table 2 4 85 := by decide +kernel
private theorem x86 : meshPoint table 2 4 86 := by decide +kernel
private theorem x87 : meshPoint table 2 4 87 := by decide +kernel
theorem checked (a : meshPoint table 2 4 1) (b : meshPoint table 2 4 45) : interval table 2 4 84 4 :=
  (concatenate (singleton x84) (concatenate (singleton x85) (concatenate (singleton x86) (singleton x87))))
end AdS4CFT3.MellinOddKKSixthR2Charges84
