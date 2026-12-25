import AdS4CFT3.MellinOddKKFirstRadialWeightShifts
import AdS4CFT3.MellinOddKKFirstRadialPublishedFactor
/-!
# The original first radial absolute head ratio

The unique original ratio01 theorem resides here without its
unrelated second-inward combined-polynomial import. The original
PrimaryHead module re-exports it unchanged. ActualAncestors
needs only this first radial head ratio.
-/
namespace AdS4CFT3.MellinOddKKSecondRadialPrimaryHead
open MellinOddKKFirstRadialPublishedFactor (ward)
open MellinOddKKChargeReadout (head₀)
noncomputable section

theorem ratio01 {p:ℚ} (hp:1<p) (j:ℕ):
    head₀ p 1 j/head₀ p 0 j=ward (p+2) j/(16*ward p j):=by
  have H:=MellinOddKKFirstRadialWeightShifts.head_ratio hp j
  have P:head₀ p 0 j≠0:=(MellinOddKKFiniteWardWindow.head_pos hp 0 j).ne'
  have Q:head₀ p 1 j≠0:=(MellinOddKKFiniteWardWindow.head_pos hp 1 j).ne'
  have V:ward p j≠0:=(MellinOddKKFiniteWardWindow.ward_pos hp j).ne'
  have W:ward (p+2) j≠0:=(MellinOddKKFiniteWardWindow.ward_pos (by linarith) j).ne'
  rw [show head₀ p 1 j/head₀ p 0 j=(head₀ p 0 j/head₀ p 1 j)⁻¹ by field_simp [P,Q],H]
  field_simp [V,W] <;> ring

#print axioms ratio01
end
end AdS4CFT3.MellinOddKKSecondRadialPrimaryHead
