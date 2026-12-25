import AdS4CFT3.MellinOddKKFifthSpinTenRay
import AdS4CFT3.MellinOddKKFifthSpinEightResidual
/-! # Universal first radial spin-eight primary, including the spin-ten ancestor -/
namespace AdS4CFT3.MellinOddKKFifthSpinEightRay
open MellinOddKKTriangularReplay (cell)
open MellinOddKKFifthTriangle (table)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKFifthSpinEightResidual (edge)
theorem all_prefix {p:ℚ} (hp:1<p) (i j:ℕ) (d:i+j=5) (ri:i≤1):cell p (table p) i j=table p i j := by
  rcases lt_or_eq_of_le ri with prev|rfl
  · exact MellinOddKKFifthSpinTenRay.all_prefix hp i j d (by omega)
  · obtain rfl:j=4:=by omega
    exact edge hp

theorem primary {p:ℚ} (hp:1<p):spectrum p 1 4=table p 1 4 :=
  MellinOddKKFifthPrefixGeometry.realized hp (R:=1) (all_prefix hp) (by decide) (by decide)

#print axioms primary
end AdS4CFT3.MellinOddKKFifthSpinEightRay
