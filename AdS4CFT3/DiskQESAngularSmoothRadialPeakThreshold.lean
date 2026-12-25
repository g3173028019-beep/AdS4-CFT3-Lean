import AdS4CFT3.DiskQESAngularSmoothRadialStatePhaseClassification

/-!
# Complete sharp scalar threshold for arbitrary smooth prescribed radial sources

The physical tail saturation has a true compact maximum,
and scales exactly as ε² times the unit-amplitude maximum.
For a supplied radial L² source differentiable throughout
the actual interior, the peak classification is complete:
  peak < 1: exact physical weak QES exists uniquely;
  peak = 1: finite exact entropy infimum, unattained;
  peak > 1: no dual certificate, entropy unbounded below.
All variational classes are full physical periodic weak
classes. This describes an explicit independent state
force model, rather than claiming generic QFT entropy
or arbitrary nonradial state existence.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def radialStatePeakSaturation (eps : ℝ) (F : ℝ→ℝ):ℝ:=
  sSup (radialActualSaturation eps F '' Icc (0:ℝ) 1)

theorem radial_state_peak_value_of_max (eps : ℝ) (F : ℝ→ℝ) {a : ℝ}
    (A : a∈Icc (0:ℝ) 1) (M : IsMaxOn (radialActualSaturation eps F) (Icc (0:ℝ) 1) a):
    radialStatePeakSaturation eps F=radialActualSaturation eps F a := by
  unfold radialStatePeakSaturation
  have B:BddAbove (radialActualSaturation eps F '' Icc (0:ℝ) 1):=
    ⟨_,by rintro _ ⟨t,T,rfl⟩;exact M T⟩
  have N:(radialActualSaturation eps F '' Icc (0:ℝ) 1).Nonempty:=⟨_,⟨a,A,rfl⟩⟩
  exact le_antisymm (csSup_le N (by rintro _ ⟨t,T,rfl⟩; exact M T)) (le_csSup B ⟨a,A,rfl⟩)

theorem radial_state_peak_attained {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F) (eps : ℝ):
    ∃a∈Icc (0:ℝ) 1,IsMaxOn (radialActualSaturation eps F) (Icc (0:ℝ) 1) a ∧
      radialStatePeakSaturation eps F=radialActualSaturation eps F a := by
  obtain ⟨a,A,M⟩:=isCompact_Icc.exists_isMaxOn (show (Icc (0:ℝ) 1).Nonempty from ⟨0,by norm_num⟩)
    (radial_actual_saturation_continuousOn S eps)
  exact ⟨a,A,M,radial_state_peak_value_of_max eps F A M⟩

theorem radial_state_peak_nonneg {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F) (eps : ℝ):
    0≤radialStatePeakSaturation eps F := by
  obtain ⟨a,A,M,Z⟩:=radial_state_peak_attained S eps
  rw [Z]
  have B:=M (show (0:ℝ)∈Icc 0 1 by norm_num)
  change radialActualSaturation eps F 0≤radialActualSaturation eps F a at B
  rwa [radial_saturation_rim_value] at B

theorem radial_state_peak_scale {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F) (eps : ℝ):
    radialStatePeakSaturation eps F=eps^2*radialStatePeakSaturation 1 F := by
  obtain ⟨a,A,M,Z⟩:=radial_state_peak_attained S 1
  have B:IsMaxOn (radialActualSaturation eps F) (Icc (0:ℝ) 1) a:=by
    intro t T
    change radialActualSaturation eps F t≤radialActualSaturation eps F a
    have Q:=mul_le_mul_of_nonneg_left (M T) (sq_nonneg eps)
    rw [←radial_actual_saturation_scale 1 eps F t,←radial_actual_saturation_scale 1 eps F a,mul_one] at Q
    exact Q
  rw [radial_state_peak_value_of_max eps F A B,Z,←radial_actual_saturation_scale 1 eps F a,mul_one]

theorem positive_radial_peak_interior {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F) (eps : ℝ)
    (Z : 0<radialStatePeakSaturation eps F):
    ∃a∈Ioo (0:ℝ) 1,IsMaxOn (radialActualSaturation eps F) (Icc (0:ℝ) 1) a ∧
      radialStatePeakSaturation eps F=radialActualSaturation eps F a := by
  obtain ⟨a,A,M,Q⟩:=radial_state_peak_attained S eps
  have R:0<radialActualSaturation eps F a:=Q ▸ Z
  have L:a≠0:=by intro H;rw [H,radial_saturation_rim_value] at R;exact lt_irrefl _ R
  have U:a≠1:=by intro H;rw [H,radial_saturation_axis_value] at R;exact lt_irrefl _ R
  exact ⟨a,⟨lt_of_le_of_ne A.1 (Ne.symm L),lt_of_le_of_ne A.2 U⟩,M,Q⟩

theorem actual_smooth_radial_full_qes_exists_iff_peak_subcritical {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F)
    (D : ∀t∈Ioo (0:ℝ) 1,DifferentiableAt ℝ F t) {eps : ℝ} (E : 0<eps):
    (∃u:periodicPhysicalClosure H P,exactPeriodicQESResidual H P u (generalRadialDiskForce S) eps=0)↔
      radialStatePeakSaturation eps F<1 := by
  constructor
  · rintro ⟨u,U⟩
    by_contra! B
    obtain ⟨a,A,M,Z⟩:=positive_radial_peak_interior S eps (zero_lt_one.trans_le B)
    have Q:1≤radialActualSaturation eps F a:=Z ▸ B
    rcases Q.eq_or_lt with C|C
    · exact actual_smooth_radial_critical_no_primal_at_peak H P S E A (D a A) M C.symm ⟨u,U⟩
    · have K:=actual_exact_affine_qes_current_certificate H P (generalRadialDiskForce S) E.ne' u U
      exact actual_smooth_radial_supercritical_no_dual_at_peak H P S E A (D a A) M C ⟨_,K⟩
  · intro B
    obtain ⟨a,A,M,Z⟩:=radial_state_peak_attained S eps
    have G:∀t∈Ioo (0:ℝ) 1,0<exactRadialCurrentGap t (radialAffineStateCurrent eps F t):=by
      intro t T
      change 0<1-radialActualSaturation eps F t
      exact sub_pos.mpr ((M (Ioo_subset_Icc_self T)).trans_lt (Z ▸ B))
    exact ExistsUnique.exists (actual_radial_pointwise_subcritical_qes_exists_unique H P S E G)

theorem actual_smooth_radial_entropy_bddBelow_iff_peak_nonsupercritical {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F)
    (D : ∀t∈Ioo (0:ℝ) 1,DifferentiableAt ℝ F t) {eps : ℝ} (E : 0<eps):
    BddBelow (range (fun u:periodicPhysicalClosure H P=>
      actualExactWeakGeneralizedEntropy H P (actualAffineStateEntropy (generalRadialDiskForce S)) u eps))↔
      radialStatePeakSaturation eps F≤1 := by
  rw [actual_affine_generalized_entropy_bddBelow_iff_feasible_dual H P _ E]
  constructor
  · rintro ⟨j,J⟩
    by_contra! B
    obtain ⟨a,A,M,Z⟩:=positive_radial_peak_interior S eps (zero_lt_one.trans B)
    exact actual_smooth_radial_supercritical_no_dual_at_peak H P S E A (D a A) M (Z ▸ B) ⟨j,J⟩
  · intro B
    obtain ⟨a,A,M,Z⟩:=radial_state_peak_attained S eps
    refine ⟨_,general_radial_current_certificate H P S eps ?_⟩
    intro t T
    change 0≤1-radialActualSaturation eps F t
    exact sub_nonneg.mpr ((M (Ioo_subset_Icc_self T)).trans (Z ▸ B))

#print axioms actual_smooth_radial_full_qes_exists_iff_peak_subcritical
#print axioms actual_smooth_radial_entropy_bddBelow_iff_peak_nonsupercritical
end AdS4CFT3.DiskQES.Angular
