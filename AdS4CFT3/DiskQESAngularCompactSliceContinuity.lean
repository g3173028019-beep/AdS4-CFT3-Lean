import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Restricting continuous physical coefficients to compact current slices

The two coordinate insertions into a radial strip preserve
continuity of a jointly continuous scalar current.
-/
noncomputable section
open Set
namespace AdS4CFT3.DiskQES.Angular

theorem compact_joint_radial_slice {r s : ℝ} {f : ℝ×ℝ→ℝ}
    (F : ContinuousOn f (Icc r s ×ˢ univ)) (φ : ℝ):
    ContinuousOn (fun t=>f (t,φ)) (Icc r s) := by
  have M:Continuous (fun t:ℝ=>(t,φ)):=continuous_id.prodMk continuous_const
  exact F.comp M.continuousOn (fun t T=>⟨T,mem_univ _⟩)

theorem compact_joint_angle_slice {t : ℝ} {f : ℝ×ℝ→ℝ}
    (F : ContinuousOn f (Icc t t ×ˢ univ)):
    Continuous (fun φ=>f (t,φ)) := by
  rw [←continuousOn_univ]
  have M:Continuous (fun φ:ℝ=>(t,φ)):=continuous_const.prodMk continuous_id
  exact F.comp M.continuousOn (fun φ _=>⟨⟨le_rfl,le_rfl⟩,mem_univ _⟩)

#print axioms compact_joint_radial_slice
#print axioms compact_joint_angle_slice
end AdS4CFT3.DiskQES.Angular
