import AdS4CFT3.DiskQESAngularPeriodicWeakEnergyCorrection

/-!
# The complete periodic weak disk correction has a reconstructed height

The periodic energy closure lies within the previously
constructed physical chart closure. Its canonical L²
height has both true local weighted weak derivatives,
vanishing averaged physical boundary trace, and genuine
2π-periodic physical approximants converging in height
and gradient norm. The periodic Hilbert projection is
unique on its periodic closure. This is the correctly
identified weak disk-circle problem rather than a free
rectangular angular-boundary problem.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem periodic_cubic_weak_equation_on_closure {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    {B : ℝ} (B0 : 0≤B) (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B)
    {w : DiskEnergyHilbert} (W : w∈periodicPhysicalClosure H P):
    inner ℝ (periodicCubicWeakCorrection H P B0 D) w=inner ℝ (cubicEnergySourceVector H B0 D) w := by
  unfold periodicCubicWeakCorrection
  rw [(periodicPhysicalClosure H P).inner_starProjection_left_eq_right,
    (periodicPhysicalClosure H P).starProjection_eq_self_iff.mpr W]

theorem periodic_cubic_weak_solution_unique {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    {B : ℝ} (B0 : 0≤B) (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B)
    {u : DiskEnergyHilbert} (U : u∈periodicPhysicalClosure H P)
    (W : ∀w∈periodicPhysicalClosure H P,inner ℝ u w=inner ℝ (cubicEnergySourceVector H B0 D) w):
    u=periodicCubicWeakCorrection H P B0 D := by
  let v:=periodicCubicWeakCorrection H P B0 D
  have V:v∈periodicPhysicalClosure H P:=(periodicPhysicalClosure H P).starProjection_apply_mem _
  have E:u-v∈periodicPhysicalClosure H P:=(periodicPhysicalClosure H P).sub_mem U V
  have K:inner ℝ (u-v) (u-v)=0:=by
    rw [inner_sub_left,W (u-v) E,periodic_cubic_weak_equation_on_closure H P B0 D E,sub_self]
  have Z:‖u-v‖^2=0:=by rwa [real_inner_self_eq_norm_sq] at K
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith only [Z,sq_nonneg ‖u-v‖]))

theorem periodic_closure_actual_height_approximants {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀) (P : CirclePeriodicGraph h₀)
    {u : DiskEnergyHilbert} (U : u∈periodicPhysicalClosure H P):
    ∃g : ℕ→{g : ℝ→ℝ→ℝ // PhysicalFiniteGraph g ∧ CirclePeriodicGraph g},
      Tendsto (fun n=>diskEnergyVector (g n).2.1) atTop (𝓝 u) ∧
      Tendsto (fun n=>diskPhysicalHeightL2 (g n).2.1) atTop (𝓝 (physicalClosureHeight H (periodic_gradient_closure_le H P U))) := by
  obtain ⟨g,L⟩:=periodic_closure_actual_approximants H P U
  let f:=fun n : ℕ=>(⟨(g n).1,(g n).2.1⟩:{h : ℝ→ℝ→ℝ // PhysicalFiniteGraph h})
  exact ⟨g,L,physical_closure_height_actual_limit H (periodic_gradient_closure_le H P U) f L⟩

theorem periodic_closure_reconstructed_radial_derivative {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀) (P : CirclePeriodicGraph h₀)
    {u : DiskEnergyHilbert} (U : u∈periodicPhysicalClosure H P) {a b : ℝ} {ψ v : ℝ×ℝ→ℝ}
    (T : PhysicalRadialWeakTest a b ψ v):
    inner ℝ (physicalClosureHeight H (periodic_gradient_closure_le H P U)) (T.height_test.toLp (radialCompactTest a b v))+
      inner ℝ (u 0) (T.gradient_test.toLp (radialWeightedCompactTest a b ψ))=0 :=
  reconstructed_height_radial_weak_derivative H (periodic_gradient_closure_le H P U) T

theorem periodic_closure_reconstructed_angular_derivative {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀) (P : CirclePeriodicGraph h₀)
    {u : DiskEnergyHilbert} (U : u∈periodicPhysicalClosure H P) {a b : ℝ} {ψ v : ℝ×ℝ→ℝ}
    (T : PhysicalAngularWeakTest a b ψ v):
    inner ℝ (physicalClosureHeight H (periodic_gradient_closure_le H P U)) (T.height_test.toLp (angularCompactTest a b v))+
      inner ℝ (u 1) (T.gradient_test.toLp (angularWeightedCompactTest a b ψ))=0 :=
  reconstructed_height_angular_weak_derivative H (periodic_gradient_closure_le H P U) T

#print axioms periodic_cubic_weak_solution_unique
#print axioms periodic_closure_actual_height_approximants
end AdS4CFT3.DiskQES.Angular
