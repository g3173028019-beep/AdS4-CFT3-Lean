import AdS4CFT3.DiskQESAngularRadialGapEndpointLimits
import AdS4CFT3.DiskQESAngularUniformGapRadialExactQES

/-!
# State-specific actual radial QES existence: pointwise subcriticality suffices

Actual radial tail saturation is continuous on the
closed physical chart with zero endpoint values.
Consequently strict subcriticality at every interior
depth implies a genuine uniform positive gap by
compactness, and the reconstructed exact finite graph
exists in the complete periodic physical trial space.
This is an exact state-specific condition, not merely
a global norm-small sufficient premise.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem radial_saturation_rim_value (eps : ℝ) (F : ℝ→ℝ):
    radialActualSaturation eps F 0=0 := by
  unfold radialActualSaturation
  simp

theorem radial_saturation_axis_value (eps : ℝ) (F : ℝ→ℝ):
    radialActualSaturation eps F 1=0 := by
  unfold radialActualSaturation radialAffineStateCurrent
  simp

theorem radial_actual_saturation_continuousOn {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F)
    (eps : ℝ):ContinuousOn (radialActualSaturation eps F) (Icc (0:ℝ) 1) := by
  intro t T
  by_cases A:t=0
  · subst t
    have C:ContinuousWithinAt (radialActualSaturation eps F) (Ioi (0:ℝ)) 0:=by
      rw [ContinuousWithinAt,radial_saturation_rim_value]
      exact radial_saturation_rim_limit S eps
    exact (continuousWithinAt_Ioi_iff_Ici.mp C).mono (fun x X=>X.1)
  by_cases B:t=1
  · subst t
    have C:ContinuousWithinAt (radialActualSaturation eps F) (Iio (1:ℝ)) 1:=by
      rw [ContinuousWithinAt,radial_saturation_axis_value]
      exact radial_saturation_axis_limit S eps
    exact (continuousWithinAt_Iio_iff_Iic.mp C).mono (fun x X=>X.2)
  have X:t∈Ioo (0:ℝ) 1:=⟨lt_of_le_of_ne T.1 (fun H=>A H.symm),lt_of_le_of_ne T.2 B⟩
  have P:0<radialWeight t:=div_pos (ang_pos X) (sq_pos_of_pos X.1)
  have J:ContinuousAt (radialAffineStateCurrent eps F) t:=(general_radial_current_derivative S eps X).continuousAt
  have W:ContinuousAt radialWeight t:=(radial_weight_diff X).continuousAt
  unfold radialActualSaturation
  exact (((continuous_id.continuousAt.pow 2).mul (J.pow 2)).div W P.ne').continuousWithinAt

theorem actual_radial_pointwise_gap_uniform {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F)
    (eps : ℝ)
    (G : ∀t∈Ioo (0:ℝ) 1,0<exactRadialCurrentGap t (radialAffineStateCurrent eps F t)):
    ∃δ>0,∀t∈Ioo (0:ℝ) 1,δ≤exactRadialCurrentGap t (radialAffineStateCurrent eps F t) := by
  let f:=radialActualSaturation eps F
  obtain ⟨z,Z,M⟩:=isCompact_Icc.exists_isMaxOn (show (Icc (0:ℝ) 1).Nonempty from ⟨0,by norm_num⟩)
    (radial_actual_saturation_continuousOn S eps)
  have L:f z<1:=by
    by_cases A:z=0
    · rw [A];unfold f;rw [radial_saturation_rim_value];norm_num
    by_cases B:z=1
    · rw [B];unfold f;rw [radial_saturation_axis_value];norm_num
    have X:z∈Ioo (0:ℝ) 1:=⟨lt_of_le_of_ne Z.1 (fun H=>A H.symm),lt_of_le_of_ne Z.2 B⟩
    exact sub_pos.mp (G z X)
  refine ⟨1-f z,sub_pos.mpr L,?_⟩
  intro t T
  change 1-f z≤1-f t
  exact sub_le_sub_left (M (Ioo_subset_Icc_self T)) 1

theorem actual_radial_pointwise_subcritical_qes_exists_unique {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F) {eps : ℝ} (E : 0<eps)
    (G : ∀t∈Ioo (0:ℝ) 1,0<exactRadialCurrentGap t (radialAffineStateCurrent eps F t)):
    ∃!u:periodicPhysicalClosure H P,exactPeriodicQESResidual H P u (generalRadialDiskForce S) eps=0 := by
  obtain ⟨δ,D,K⟩:=actual_radial_pointwise_gap_uniform S eps G
  exact actual_general_radial_uniform_gap_qes_exists_unique H P S E D K

theorem actual_radial_uniform_gap_norm_sharp_bound {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F)
    {eps t : ℝ} (E : 0≤eps) (T : t∈Ioo (0:ℝ) 1):
    radialActualSaturation eps F t≤(eps*radialAffineSourceNorm F)^2/2 := by
  let a:=eps*radialAffineSourceNorm F
  have A:0≤a:=mul_nonneg E (radial_affine_source_norm_nonneg F)
  have J:=radial_affine_current_tail_bound E S.sourceL2 T
  have B:radialAffineStateCurrent eps F t ^ 2≤a^2*(1-t):=by
    have Y:|radialAffineStateCurrent eps F t|^2≤(a*sqrt (1-t))^2:=
      (sq_le_sq₀ (abs_nonneg _) (mul_nonneg A (sqrt_nonneg _))).mpr J
    rwa [sq_abs,mul_pow,sq_sqrt (sub_nonneg.mpr T.2.le)] at Y
  have C:t^4≤t:=by
    have W:t^3≤1:=pow_le_one₀ T.1.le T.2.le
    nlinarith only [mul_le_mul_of_nonneg_left W T.1.le]
  have R:0<radialWeight t:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
  have L:t^2*(a^2*(1-t))/radialWeight t=a^2*t^4/(1+t):=by
    apply (div_eq_div_iff R.ne' (show 0<1+t by linarith only [T.1]).ne').mpr
    unfold radialWeight ang
    field_simp [T.1.ne']
    ring
  unfold radialActualSaturation
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left B (sq_nonneg t)) R.le).trans
  rw [L]
  apply (div_le_iff₀ (show 0<1+t by linarith only [T.1])).mpr
  have W:2*t^4≤1+t:=by linarith only [C,T.2]
  nlinarith only [mul_le_mul_of_nonneg_left W (sq_nonneg a)]

theorem actual_radial_qes_exists_sharp_norm_sufficient {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F) {eps : ℝ} (E : 0<eps)
    (A : (eps*radialAffineSourceNorm F)^2<2):
    ∃!u:periodicPhysicalClosure H P,exactPeriodicQESResidual H P u (generalRadialDiskForce S) eps=0 := by
  apply actual_radial_pointwise_subcritical_qes_exists_unique H P S E
  intro t T
  change 0<1-radialActualSaturation eps F t
  linarith only [actual_radial_uniform_gap_norm_sharp_bound S E.le T,A]

#print axioms actual_radial_pointwise_subcritical_qes_exists_unique
#print axioms actual_radial_qes_exists_sharp_norm_sufficient
end AdS4CFT3.DiskQES.Angular
