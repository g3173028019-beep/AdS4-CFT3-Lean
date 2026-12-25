import AdS4CFT3.DiskQESAngularIndependentNoncompactGeneralSourceEndpoint

/-!
# Exact convexity of the true optimal dual cost as a function of measured affine state
Although nonlinear primal QES graphs do not superpose,
the actual feasible dual balances are affine in the
state force. Blending optimal currents gives a
feasible comparison for the blended independent
state, and exact convexity of the dual density
bounds the optimal dual value. At the midpoint the
bound has a genuine strong norm gap between the
two optimal measured currents. Consequently the
original generalized-entropy infimum (negative dual
cost divided by ε) is concave in the specified
affine force on the feasible domain.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def physicalAffineOptimalDualValue {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ):ℝ:=
  sInf (physicalAffineDualCostSet H P F eps)

theorem actual_affine_optimal_dual_value_eq_cost {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ) (j : DiskEnergyHilbert)
    (J : PhysicalAffineQESDualCertificate H P F eps j)
    (M : ∀k,PhysicalAffineQESDualCertificate H P F eps k→actualWeakAreaDualCost j≤actualWeakAreaDualCost k):
    physicalAffineOptimalDualValue H P F eps=actualWeakAreaDualCost j := by
  unfold physicalAffineOptimalDualValue
  have B:=actual_affine_dual_cost_set_bddBelow H P F eps
  have N:(physicalAffineDualCostSet H P F eps).Nonempty:=⟨_,⟨j,J,rfl⟩⟩
  exact le_antisymm (csInf_le B ⟨j,J,rfl⟩) (le_csInf N (by rintro _ ⟨k,K,rfl⟩;exact M k K))

theorem actual_affine_optimal_dual_value_nonneg {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    (S : ∃j,PhysicalAffineQESDualCertificate H P F eps j):
    0≤physicalAffineOptimalDualValue H P F eps := by
  obtain ⟨j,J,_⟩:=actual_physical_affine_dual_minimum_exists_unique H P F eps S
  rw [actual_affine_optimal_dual_value_eq_cost H P F eps j J.1 J.2]
  exact actual_weak_dual_cost_nonneg j J.1.1

theorem actual_affine_optimal_dual_value_le_feasible {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ) (j : DiskEnergyHilbert)
    (J : PhysicalAffineQESDualCertificate H P F eps j):
    physicalAffineOptimalDualValue H P F eps≤actualWeakAreaDualCost j :=
  csInf_le (actual_affine_dual_cost_set_bddBelow H P F eps) ⟨j,J,rfl⟩

theorem actual_affine_dual_state_blend_certificate {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) {F G : DiskGradientL2} (eps : ℝ)
    {j k : DiskEnergyHilbert} (J : PhysicalAffineQESDualCertificate H P F eps j)
    (K : PhysicalAffineQESDualCertificate H P G eps k) {s : ℝ} (S0 : 0≤s) (S1 : s≤1):
    PhysicalAffineQESDualCertificate H P ((1-s) • F+s • G) eps (physicalDualBlend j k s) := by
  refine ⟨actual_physical_dual_blend_admissible J.1 K.1 S0 S1,?_⟩
  intro v
  unfold physicalDualBlend
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  linear_combination (1-s)*(J.2 v)+s*(K.2 v)

theorem actual_weak_dual_blend_cost_convex {j k : DiskEnergyHilbert}
    (J : PhysicalDualCurrentAdmissible j) (K : PhysicalDualCurrentAdmissible k) {s : ℝ} (S0 : 0≤s) (S1 : s≤1):
    actualWeakAreaDualCost (physicalDualBlend j k s)≤
      (1-s)*actualWeakAreaDualCost j+s*actualWeakAreaDualCost k := by
  have I:=actual_weak_area_dual_density_integrable _ (actual_physical_dual_blend_admissible J K S0 S1)
  have A:Integrable (fun x=>(1-s)*actualWeakAreaDualDensity j x) diskMeasure:=
    (actual_weak_area_dual_density_integrable j J).const_mul _
  have B:Integrable (fun x=>s*actualWeakAreaDualDensity k x) diskMeasure:=
    (actual_weak_area_dual_density_integrable k K).const_mul _
  unfold actualWeakAreaDualCost
  rw [←integral_const_mul,←integral_const_mul,←integral_add A B]
  exact integral_mono_ae I (A.add B) (actual_weak_dual_blend_density_convex J K S0 S1)

theorem actual_affine_optimal_dual_value_convex {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) {F G : DiskGradientL2} (eps : ℝ)
    (U : ∃j,PhysicalAffineQESDualCertificate H P F eps j)
    (V : ∃k,PhysicalAffineQESDualCertificate H P G eps k) {s : ℝ} (S0 : 0≤s) (S1 : s≤1):
    physicalAffineOptimalDualValue H P ((1-s) • F+s • G) eps≤
      (1-s)*physicalAffineOptimalDualValue H P F eps+s*physicalAffineOptimalDualValue H P G eps := by
  obtain ⟨j,⟨J,M⟩,_⟩:=actual_physical_affine_dual_minimum_exists_unique H P F eps U
  obtain ⟨k,⟨K,N⟩,_⟩:=actual_physical_affine_dual_minimum_exists_unique H P G eps V
  have A:=actual_affine_dual_state_blend_certificate H P eps J K S0 S1
  rw [actual_affine_optimal_dual_value_eq_cost H P F eps j J M,
    actual_affine_optimal_dual_value_eq_cost H P G eps k K N]
  exact (actual_affine_optimal_dual_value_le_feasible H P _ eps _ A).trans (actual_weak_dual_blend_cost_convex J.1 K.1 S0 S1)

theorem actual_affine_optimal_dual_midpoint_state_gap {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) {F G : DiskGradientL2} (eps : ℝ)
    {j k : DiskEnergyHilbert} (J : PhysicalAffineQESDualCertificate H P F eps j)
    (K : PhysicalAffineQESDualCertificate H P G eps k)
    (U : ∀z,PhysicalAffineQESDualCertificate H P F eps z→actualWeakAreaDualCost j≤actualWeakAreaDualCost z)
    (V : ∀z,PhysicalAffineQESDualCertificate H P G eps z→actualWeakAreaDualCost k≤actualWeakAreaDualCost z):
    physicalAffineOptimalDualValue H P ((1/2:ℝ) • (F+G)) eps+‖j-k‖^2/8≤
      (physicalAffineOptimalDualValue H P F eps+physicalAffineOptimalDualValue H P G eps)/2 := by
  have A:=actual_affine_dual_state_blend_certificate H P eps J K (s:=1/2) (by norm_num) (by norm_num)
  have E:((1-(1/2:ℝ)) • F+(1/2:ℝ) • G)=(1/2:ℝ) • (F+G):=by module
  have D:physicalDualBlend j k (1/2)=physicalDualMidpoint j k:=by unfold physicalDualBlend physicalDualMidpoint;module
  rw [E,D] at A
  have B:=actual_affine_optimal_dual_value_le_feasible H P _ eps _ A
  have C:=actual_weak_dual_midpoint_strong_convexity J.1 K.1
  rw [actual_affine_optimal_dual_value_eq_cost H P F eps j J U,
    actual_affine_optimal_dual_value_eq_cost H P G eps k K V]
  linarith only [B,C]

#print axioms actual_affine_optimal_dual_value_convex
#print axioms actual_affine_optimal_dual_midpoint_state_gap
end AdS4CFT3.DiskQES.Angular
