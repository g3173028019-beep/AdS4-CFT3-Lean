import AdS4CFT3.DiskQESAngularAffineDualStateConvexity

/-!
# Actual dual value bounds along an independent affine-state segment
For a measured state line F+sG whose two endpoint
states s=±1 have feasible physical certificates,
every interior state also has an actual certificate
by true convex current blending. Its optimal dual
cost is nonnegative and at most the maximum actual
endpoint comparison costs. This supplies a real
bounded convex state-value function without needing
original QES attainment anywhere on the segment.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def physicalAffineStateLine (F G : DiskGradientL2) (s : ℝ):DiskGradientL2:=F+s • G

def physicalAffineStateLineDualValue {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F G : DiskGradientL2) (eps s : ℝ):ℝ:=
  physicalAffineOptimalDualValue H P (physicalAffineStateLine F G s) eps

theorem physical_affine_state_line_blend (F G : DiskGradientL2) (s t r : ℝ):
    (1-r) • physicalAffineStateLine F G s+r • physicalAffineStateLine F G t=
      physicalAffineStateLine F G ((1-r)*s+r*t) := by
  unfold physicalAffineStateLine
  module

theorem actual_affine_state_line_feasible {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F G : DiskGradientL2) (eps : ℝ)
    {j k : DiskEnergyHilbert} (J : PhysicalAffineQESDualCertificate H P (physicalAffineStateLine F G (-1)) eps j)
    (K : PhysicalAffineQESDualCertificate H P (physicalAffineStateLine F G 1) eps k)
    {s : ℝ} (S : s∈Icc (-1:ℝ) 1):
    ∃v:DiskEnergyHilbert,PhysicalAffineQESDualCertificate H P (physicalAffineStateLine F G s) eps v := by
  let r:=(s+1)/2
  have R0:0≤r:=by unfold r;linarith only [S.1]
  have R1:r≤1:=by unfold r;linarith only [S.2]
  have A:=actual_affine_dual_state_blend_certificate H P eps J K R0 R1
  rw [physical_affine_state_line_blend] at A
  have E:(1-r)*(-1)+r*1=s:=by unfold r;ring
  rw [E] at A
  exact ⟨physicalDualBlend j k r,A⟩

theorem actual_affine_state_line_dual_value_bound {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F G : DiskGradientL2) (eps : ℝ)
    {j k : DiskEnergyHilbert} (J : PhysicalAffineQESDualCertificate H P (physicalAffineStateLine F G (-1)) eps j)
    (K : PhysicalAffineQESDualCertificate H P (physicalAffineStateLine F G 1) eps k)
    {s : ℝ} (S : s∈Icc (-1:ℝ) 1):
    0≤physicalAffineStateLineDualValue H P F G eps s ∧
      physicalAffineStateLineDualValue H P F G eps s≤max (actualWeakAreaDualCost j) (actualWeakAreaDualCost k) := by
  let r:=(s+1)/2
  have R0:0≤r:=by unfold r;linarith only [S.1]
  have R1:r≤1:=by unfold r;linarith only [S.2]
  have A:=actual_affine_dual_state_blend_certificate H P eps J K R0 R1
  rw [physical_affine_state_line_blend] at A
  have E:(1-r)*(-1)+r*1=s:=by unfold r;ring
  rw [E] at A
  refine ⟨actual_affine_optimal_dual_value_nonneg H P _ eps ⟨_,A⟩,?_⟩
  have V:=actual_affine_optimal_dual_value_le_feasible H P _ eps _ A
  have B:=actual_weak_dual_blend_cost_convex J.1 K.1 R0 R1
  change _≤max (actualWeakAreaDualCost j) (actualWeakAreaDualCost k)
  exact (V.trans B).trans (by
    have L:=mul_le_mul_of_nonneg_left (le_max_left (actualWeakAreaDualCost j) (actualWeakAreaDualCost k)) (sub_nonneg.mpr R1)
    have Q:=mul_le_mul_of_nonneg_left (le_max_right (actualWeakAreaDualCost j) (actualWeakAreaDualCost k)) R0
    nlinarith only [L,Q])

theorem actual_affine_state_line_dual_value_convex {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F G : DiskGradientL2) (eps : ℝ)
    {j k : DiskEnergyHilbert} (J : PhysicalAffineQESDualCertificate H P (physicalAffineStateLine F G (-1)) eps j)
    (K : PhysicalAffineQESDualCertificate H P (physicalAffineStateLine F G 1) eps k)
    {s t r : ℝ} (S : s∈Icc (-1:ℝ) 1) (T : t∈Icc (-1:ℝ) 1) (R0 : 0≤r) (R1 : r≤1):
    physicalAffineStateLineDualValue H P F G eps ((1-r)*s+r*t)≤
      (1-r)*physicalAffineStateLineDualValue H P F G eps s+r*physicalAffineStateLineDualValue H P F G eps t := by
  have A:=actual_affine_optimal_dual_value_convex H P eps
    (actual_affine_state_line_feasible H P F G eps J K S) (actual_affine_state_line_feasible H P F G eps J K T) R0 R1
  rw [physical_affine_state_line_blend F G s t r] at A
  exact A

#print axioms actual_affine_state_line_dual_value_convex
end AdS4CFT3.DiskQES.Angular
