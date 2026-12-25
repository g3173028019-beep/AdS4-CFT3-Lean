import AdS4CFT3.M2AllRankProtectedStressEightSlotShapeSum
import AdS4CFT3.M2AllRankProtectedStressEightSlotCanonical0
import AdS4CFT3.M2AllRankProtectedStressEightSlotCanonical1
import AdS4CFT3.M2AllRankProtectedStressEightSlotCanonical2
import AdS4CFT3.M2AllRankProtectedStressEightSlotCanonical3
import AdS4CFT3.M2AllRankProtectedStressEightSlotCanonical4
import AdS4CFT3.M2AllRankProtectedStressEightSlotCanonical5
/-! The literal all-color, all-perfect-matching original stress four-point
Wick total is exactly the independently defined three boxes and three
disconnected terms, for every finite N and arbitrary Cartan/polarization. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2AllRankProtectedStressEightSlot
open Finset M2AllRankOrdered M2FIRankTwo.Ordered
variable {N:ℕ}

theorem full_ordered_box (x:Fin N→ℝ) (y:Fin 4→Spinor):
    fullOrdered x stressNetwork y=fourPointSewings x y:=by
  rw [full_ordered_six_shapes,Fin.sum_univ_six]
  change (16:ℕ) • sewingWeight x y (canonicalSewing 0)+16 • sewingWeight x y (canonicalSewing 1)+
    16 • sewingWeight x y (canonicalSewing 2)+4 • sewingWeight x y (canonicalSewing 3)+
    4 • sewingWeight x y (canonicalSewing 4)+4 • sewingWeight x y (canonicalSewing 5)=_
  rw [Canonical0.weight_exact,Canonical1.weight_exact,Canonical2.weight_exact,
    Canonical3.weight_exact,Canonical4.weight_exact,Canonical5.weight_exact]
  simp only [nsmul_eq_mul,Nat.cast_ofNat,fourPointSewings,disconnectedBoxes,connectedBoxes,
    traceFlavor,sum_add_distrib,←mul_sum]
  ring

theorem full_charged_box (x:Fin N→ℝ) (φ:Fin 4→ℝ) (y:Fin 4→Spinor):
    fullCharged x φ stressNetwork y=fourPointSewings x y:=by
  rw [all_closed_transport_drops,full_ordered_box]

end AdS4CFT3.M2AllRankProtectedStressEightSlot
