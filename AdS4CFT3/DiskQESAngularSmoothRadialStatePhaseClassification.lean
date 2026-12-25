import AdS4CFT3.DiskQESAngularSmoothRadialCriticalInverse
import AdS4CFT3.DiskQESAngularSupercriticalConstantRadialRunaway

/-!
# Actual sharp radial affine-state phase threshold for general differentiable sources

The true peak saturation on the physical closed interval
classifies prescribed radial L² sources smooth at a
maximizing depth. Subcritical peaks imply a unique
actual physicallly admissible weak QES. Critical peaks
yield a finite exact entropy infimum, but the natural
dual optimum is not reconstructible: either its gap
vanishes on positive measure, or an actual weighted
inverse pole prevents L¹ and hence L² integrability.
Above the peak threshold any feasible dual would scale
to a strict feasible comparison at exactly critical
strength, which is incompatible with these same two
obstructions. Hence supercritical entropy is unbounded.
The primal and dual classes remain fully periodic.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
local instance : IsFiniteMeasure diskMeasure:=by unfold diskMeasure;infer_instance

theorem actual_smooth_radial_critical_no_primal_at_peak {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F) {eps a : ℝ} (E : 0<eps)
    (A : a∈Ioo (0:ℝ) 1) (D : DifferentiableAt ℝ F a)
    (M : IsMaxOn (radialActualSaturation eps F) (Icc (0:ℝ) 1) a)
    (Z : radialActualSaturation eps F a=1):
    ¬∃u:periodicPhysicalClosure H P,exactPeriodicQESResidual H P u (generalRadialDiskForce S) eps=0 := by
  rintro ⟨u,U⟩
  let j:=generalRadialNaturalCurrent S eps
  let k:=exactWeakAreaForceVector u.1
  have G:∀t∈Ioo (0:ℝ) 1,0≤exactRadialCurrentGap t (radialAffineStateCurrent eps F t):=by
    intro t T
    change 0≤1-radialActualSaturation eps F t
    exact sub_nonneg.mpr ((M (Ioo_subset_Icc_self T)).trans_eq Z)
  have J:=general_radial_current_certificate H P S eps G
  have M0:=actual_general_radial_nonsupercritical_dual_optimal H P S E G
  obtain ⟨K,_,M1⟩:=actual_exact_affine_qes_dual_attainment H P (generalRadialDiskForce S) E u U
  have Q:j=k:=actual_affine_dual_minimum_unique H P (generalRadialDiskForce S) eps J K M0 M1
  have G0:∀ᵐx ∂diskMeasure,0<actualWeakDualGap j x:=by rw [Q];exact actual_weak_area_force_gap_positive_ae u.1
  have I:PhysicalDualInverseIntegrable k:=actual_weak_area_force_inverse_integrable u.1
  rw [←Q] at I
  exact actual_smooth_critical_radial_inverse_not_L1_of_ae_gap S eps A D M Z G0 ((I 0).integrable (by norm_num))

theorem actual_smooth_radial_critical_no_strict_feasible_comparison {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F) {eps a : ℝ} (E : 0<eps)
    (A : a∈Ioo (0:ℝ) 1) (D : DifferentiableAt ℝ F a)
    (M : IsMaxOn (radialActualSaturation eps F) (Icc (0:ℝ) 1) a)
    (Z : radialActualSaturation eps F a=1):
    ¬∃k:DiskEnergyHilbert,PhysicalAffineQESDualCertificate H P (generalRadialDiskForce S) eps k ∧
      ∃δ>0,∀ᵐx ∂diskMeasure,δ≤actualWeakDualGap k x := by
  rintro ⟨k,K,δ,L,R⟩
  let j:=generalRadialNaturalCurrent S eps
  have G:∀t∈Ioo (0:ℝ) 1,0≤exactRadialCurrentGap t (radialAffineStateCurrent eps F t):=by
    intro t T
    change 0≤1-radialActualSaturation eps F t
    exact sub_nonneg.mpr ((M (Ioo_subset_Icc_self T)).trans_eq Z)
  have J:=general_radial_current_certificate H P S eps G
  have M0:=actual_general_radial_nonsupercritical_dual_optimal H P S E G
  have G0:=actual_optimal_dual_positive_gap_of_strict_feasible H P (generalRadialDiskForce S) eps j k J K M0 L R
  have I:=actual_strict_feasible_optimal_inverse_finite_area H P (generalRadialDiskForce S) eps j k J K M0 L R
  exact actual_smooth_critical_radial_inverse_not_L1_of_ae_gap S eps A D M Z G0
    (actual_dual_inverse_component_L1_of_finite_area I 0)

theorem actual_smooth_radial_supercritical_no_dual_at_peak {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F) {eps a : ℝ} (E : 0<eps)
    (A : a∈Ioo (0:ℝ) 1) (D : DifferentiableAt ℝ F a)
    (M : IsMaxOn (radialActualSaturation eps F) (Icc (0:ℝ) 1) a)
    (Z : 1<radialActualSaturation eps F a):
    ¬∃k:DiskEnergyHilbert,PhysicalAffineQESDualCertificate H P (generalRadialDiskForce S) eps k := by
  rintro ⟨k,K⟩
  let q:=radialActualSaturation eps F a
  let s:=1/sqrt q
  let e:=s*eps
  have Q:1<q:=Z
  have Q0:0<q:=zero_lt_one.trans Q
  have R:1<sqrt q:=by
    apply (sq_lt_sq₀ zero_le_one (sqrt_nonneg _)).mp
    rw [one_pow,sq_sqrt Q0.le]
    exact Q
  have S0:0<s:=div_pos zero_lt_one (sqrt_pos.mpr Q0)
  have S1:s<1:=(div_lt_iff₀ (sqrt_pos.mpr Q0)).mpr (by simpa using R)
  have L:0<1-s^2:=sub_pos.mpr (by simpa using (sq_lt_sq₀ S0.le zero_le_one).mpr S1)
  have E0:0<e:=mul_pos S0 E
  have Z0:radialActualSaturation e F a=1:=by
    unfold e
    rw [radial_actual_saturation_scale]
    change s^2*q=1
    unfold s
    rw [div_pow,one_pow,sq_sqrt Q0.le]
    exact div_mul_cancel₀ 1 Q0.ne'
  have M0:IsMaxOn (radialActualSaturation e F) (Icc (0:ℝ) 1) a:=by
    intro t T
    change radialActualSaturation e F t≤radialActualSaturation e F a
    unfold e
    rw [radial_actual_saturation_scale,radial_actual_saturation_scale]
    exact mul_le_mul_of_nonneg_left (M T) (sq_nonneg _)
  exact actual_smooth_radial_critical_no_strict_feasible_comparison H P S E0 A D M0 Z0
    ⟨s • k,actual_affine_dual_scaled_amplitude_certificate H P _ K S0.le S1.le,
      1-s^2,L,actual_scaled_current_uniform_gap K.1 s⟩

theorem actual_smooth_radial_supercritical_entropy_unbounded_at_peak {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F) {eps a : ℝ} (E : 0<eps)
    (A : a∈Ioo (0:ℝ) 1) (D : DifferentiableAt ℝ F a)
    (M : IsMaxOn (radialActualSaturation eps F) (Icc (0:ℝ) 1) a)
    (Z : 1<radialActualSaturation eps F a):
    ∀m:ℝ,∃u:periodicPhysicalClosure H P,
      actualExactWeakGeneralizedEntropy H P (actualAffineStateEntropy (generalRadialDiskForce S)) u eps<m :=
  actual_affine_no_dual_primal_unbounded_below H P _ E
    (actual_smooth_radial_supercritical_no_dual_at_peak H P S E A D M Z)

#print axioms actual_smooth_radial_critical_no_primal_at_peak
#print axioms actual_smooth_radial_supercritical_entropy_unbounded_at_peak
end AdS4CFT3.DiskQES.Angular
