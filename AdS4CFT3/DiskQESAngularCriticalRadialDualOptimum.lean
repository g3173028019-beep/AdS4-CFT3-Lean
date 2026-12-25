import AdS4CFT3.DiskQESAngularRadialPointwiseExistenceCriterion
import AdS4CFT3.DiskQESAngularSubcriticalDualScaleLimit
import AdS4CFT3.DiskQESAngularConstantRadialCriticalSaturation

/-!
# Exact full dual optimum at every nonsupercritical prescribed radial source

When actual radial tail saturation is at most one,
including an interior saturation point, the natural
current is genuinely admissible. Scale the physical
amplitude by s<1; the actual inverse finite graph
then exists, so its corresponding scaled current is
the unique true dual optimum. Any competing feasible
current scales to a valid competitor. Let s→1 from
below using true measured dual cost continuity.
The unscaled natural current is therefore optimal
even at saturation. The full original entropy
infimum is exact, without assuming primal attainment.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem general_radial_natural_current_scale {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F)
    (eps s : ℝ):
    generalRadialNaturalCurrent S (s*eps)=s • generalRadialNaturalCurrent S eps := by
  unfold generalRadialNaturalCurrent
  rw [smul_smul,mul_div_assoc]

theorem radial_actual_saturation_scale (eps s : ℝ) (F : ℝ→ℝ) (t : ℝ):
    radialActualSaturation (s*eps) F t=s^2*radialActualSaturation eps F t := by
  unfold radialActualSaturation radialAffineStateCurrent
  ring

theorem general_radial_scaled_gap_bound {F : ℝ→ℝ} {eps s : ℝ} (S0 : 0≤s) (S1 : s≤1)
    (G : ∀t∈Ioo (0:ℝ) 1,0≤exactRadialCurrentGap t (radialAffineStateCurrent eps F t))
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    1-s^2≤exactRadialCurrentGap t (radialAffineStateCurrent (s*eps) F t) := by
  have A:radialActualSaturation eps F t≤1:=sub_nonneg.mp (G t T)
  change 1-s^2≤1-radialActualSaturation (s*eps) F t
  rw [radial_actual_saturation_scale]
  exact sub_le_sub_left (by simpa using mul_le_mul_of_nonneg_left A (sq_nonneg s)) 1

theorem actual_general_radial_nonsupercritical_dual_optimal {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F) {eps : ℝ} (E : 0<eps)
    (G : ∀t∈Ioo (0:ℝ) 1,0≤exactRadialCurrentGap t (radialAffineStateCurrent eps F t)):
    ∀k,PhysicalAffineQESDualCertificate H P (generalRadialDiskForce S) eps k→
      actualWeakAreaDualCost (generalRadialNaturalCurrent S eps)≤actualWeakAreaDualCost k := by
  intro k K
  let j:=generalRadialNaturalCurrent S eps
  have J:=general_radial_current_certificate H P S eps G
  have A:∀ᶠs:ℝ in 𝓝[<] 1,s∈Ioo (0:ℝ) 1:=Ioo_mem_nhdsLT zero_lt_one
  have C:Tendsto (fun s:ℝ=>s) (𝓝[<] 1) (𝓝[Icc (0:ℝ) 1] 1):=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.mono_right nhdsWithin_le_nhds,A.mono fun _ X=>Ioo_subset_Icc_self X⟩
  have L:=((actual_dual_scaled_cost_continuity J.1).tendsto.comp C)
  have R:=((actual_dual_scaled_cost_continuity K.1).tendsto.comp C)
  simp only [Function.comp_def,id_eq,one_smul] at L R
  change actualWeakAreaDualCost j≤actualWeakAreaDualCost k
  apply le_of_tendsto_of_tendsto L R
  filter_upwards [A] with s X
  have D:0<1-s^2:=sub_pos.mpr (by simpa using (sq_lt_sq₀ X.1.le zero_le_one).mpr X.2)
  have M:=actual_general_radial_uniform_gap_dual_optimal H P S (mul_pos X.1 E) D
    (fun t T=>general_radial_scaled_gap_bound X.1.le X.2.le G T) (s • k)
    (actual_affine_dual_scaled_amplitude_certificate H P _ K X.1.le X.2.le)
  rw [general_radial_natural_current_scale] at M
  exact M

theorem actual_general_radial_nonsupercritical_entropy_infimum {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F) {eps : ℝ} (E : 0<eps)
    (G : ∀t∈Ioo (0:ℝ) 1,0≤exactRadialCurrentGap t (radialAffineStateCurrent eps F t)):
    sInf (range (fun u:periodicPhysicalClosure H P=>actualExactWeakGeneralizedEntropy H P
      (actualAffineStateEntropy (generalRadialDiskForce S)) u eps))=
      -actualWeakAreaDualCost (generalRadialNaturalCurrent S eps)/eps :=
  actual_affine_physical_generalized_entropy_infimum_eq_dual H P _ E _
    (general_radial_current_certificate H P S eps G)
    (actual_general_radial_nonsupercritical_dual_optimal H P S E G)

theorem actual_constant_radial_subcritical_qes_exists {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) {eps M : ℝ} (E : 0<eps)
    (A : (eps*M)^2*constantRadialPeakCapacity<1):
    ∃!u:periodicPhysicalClosure H P,exactPeriodicQESResidual H P u
      (generalRadialDiskForce (prescribed_constant_radial_source M)) eps=0 := by
  obtain ⟨δ,D,G⟩:=(constant_radial_uniform_gap_iff eps M).mpr A
  exact actual_general_radial_uniform_gap_qes_exists_unique H P (prescribed_constant_radial_source M) E D G

theorem actual_constant_radial_critical_gap_nonneg {eps M : ℝ}
    (A : (eps*M)^2*constantRadialPeakCapacity≤1) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    0≤exactRadialCurrentGap t (radialAffineStateCurrent eps (fun _=>M) t) := by
  rw [constant_radial_gap_exact eps M T]
  exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left
    (constant_radial_saturation_shape_max (Ioo_subset_Icc_self T)) (sq_nonneg _)).trans A)

theorem actual_constant_radial_critical_entropy_infimum {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) {eps M : ℝ} (E : 0<eps)
    (A : (eps*M)^2*constantRadialPeakCapacity=1):
    sInf (range (fun u:periodicPhysicalClosure H P=>actualExactWeakGeneralizedEntropy H P
      (actualAffineStateEntropy (generalRadialDiskForce (prescribed_constant_radial_source M))) u eps))=
      -actualWeakAreaDualCost (generalRadialNaturalCurrent (prescribed_constant_radial_source M) eps)/eps :=
  actual_general_radial_nonsupercritical_entropy_infimum H P (prescribed_constant_radial_source M) E
    (fun t T=>actual_constant_radial_critical_gap_nonneg A.le T)

#print axioms actual_general_radial_nonsupercritical_dual_optimal
#print axioms actual_constant_radial_critical_entropy_infimum
end AdS4CFT3.DiskQES.Angular
