import AdS4CFT3.DiskQESAngularExactRadialInverseLipschitz
import AdS4CFT3.DiskQESAngularRadialAffinePrimitive

/-!
# Actual nonlinear small radial response map is Lipschitz
Two prescribed actual radial L² state sources within
ε‖F‖₂≤1/2 have uniformly subcritical true currents. The
difference current is the actual tail integral of their
source difference. The genuine inverse-current derivative
estimate and actual axial integrable envelope therefore
give a full closed-chart uniform height difference
≤4ε‖F−G‖₂. This is the nonlinear radial solution map
needed for an explicit self-consistent state feedback
contraction, rather than a postulated norm bound.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem actual_radial_affine_current_sub {eps : ℝ} {F G : ℝ→ℝ}
    (S : SmallRadialAffineState eps F) (T : SmallRadialAffineState eps G) {t : ℝ} (X : t∈Ioo (0:ℝ) 1):
    radialAffineStateCurrent eps F t-radialAffineStateCurrent eps G t=
      radialAffineStateCurrent eps (F-G) t := by
  have A:IntervalIntegrable F volume t 1:=(radial_affine_source_interval_integrable S).mono_set (by
    rw [uIcc_of_le X.2.le,uIcc_of_le zero_le_one];exact Icc_subset_Icc_left X.1.le)
  have B:IntervalIntegrable G volume t 1:=(radial_affine_source_interval_integrable T).mono_set (by
    rw [uIcc_of_le X.2.le,uIcc_of_le zero_le_one];exact Icc_subset_Icc_left X.1.le)
  unfold radialAffineStateCurrent
  change _= -eps*(∫s in t..1,F s-G s)
  rw [intervalIntegral.integral_sub A B]
  ring

theorem radial_affine_source_half_current_bound {eps : ℝ} {F : ℝ→ℝ}
    (S : SmallRadialAffineState eps F) (E : eps*radialAffineSourceNorm F≤1/2)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    |radialAffineStateCurrent eps F t|≤(1/2)*sqrt (1-t) :=
  (radial_affine_current_tail_bound S.epsNonneg S.sourceL2 T).trans (mul_le_mul_of_nonneg_right E (sqrt_nonneg _))

theorem actual_radial_affine_slope_difference_envelope {eps : ℝ} {F G : ℝ→ℝ}
    (S : SmallRadialAffineState eps F) (T : SmallRadialAffineState eps G)
    (A : eps*radialAffineSourceNorm F≤1/2) (B : eps*radialAffineSourceNorm G≤1/2)
    {t : ℝ} (X : t∈Ioo (0:ℝ) 1):
    ‖radialAffineChartSlope eps F t-radialAffineChartSlope eps G t‖≤
      2*eps*radialAffineSourceNorm (F-G)*(1-t)^(-(1/2:ℝ)) := by
  rw [Real.norm_eq_abs,radial_affine_chart_slope_interior X,radial_affine_chart_slope_interior X]
  unfold radialAffineNonlinearSlope
  have U:=exact_radial_inverse_half_ball_lipschitz X
    (radial_affine_source_half_current_bound S A X) (radial_affine_source_half_current_bound T B X)
  rw [actual_radial_affine_current_sub S T X] at U
  have W:=radial_affine_current_tail_bound S.epsNonneg (S.sourceL2.sub T.sourceL2) X
  have P:0<radialWeight t:=div_pos (ang_pos X) (sq_pos_of_pos X.1)
  have C:0≤2/radialWeight t:=by positivity
  have D:=U.trans (mul_le_mul_of_nonneg_left W C)
  apply D.trans
  let J:=eps*radialAffineSourceNorm (F-G)
  have J0:0≤J:=mul_nonneg S.epsNonneg (radial_affine_source_norm_nonneg _)
  have Q:1-t≤radialWeight t:=by
    unfold radialWeight ang
    apply (le_div_iff₀ (sq_pos_of_pos X.1)).mpr
    have W:t^2≤t:=by nlinarith only [mul_le_mul_of_nonneg_left X.2.le X.1.le]
    have T0:0≤1+t-t^2:=by linarith
    nlinarith only [mul_nonneg (sub_nonneg.mpr X.2.le) T0]
  have H:0<sqrt (1-t):=sqrt_pos.mpr (sub_pos.mpr X.2)
  rw [rpow_neg (sub_nonneg.mpr X.2.le),←sqrt_eq_rpow,←div_eq_mul_inv]
  rw [show 2*eps*radialAffineSourceNorm (F-G)=2*J by unfold J;ring]
  change (2/radialWeight t)*(J*sqrt (1-t))≤2*J/sqrt (1-t)
  have K:(2/radialWeight t)*(J*sqrt (1-t))≤(2/(1-t))*(J*sqrt (1-t)):=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) (sub_pos.mpr X.2) Q)
      (mul_nonneg J0 H.le)
  exact K.trans_eq (by
    field_simp [H.ne', (sub_pos.mpr X.2).ne']
    rw [sq_sqrt (sub_nonneg.mpr X.2.le)]
    ring)

theorem actual_physical_axis_envelope_integral (L : ℝ):
    (∫x in Ioo (0:ℝ) 1,L*(1-x)^(-(1/2:ℝ)))=2*L := by
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun x:ℝ=>x^(-(1/2:ℝ))) 1]
  norm_num only [sub_self,sub_zero]
  rw [integral_rpow (Or.inl (by norm_num : (-1:ℝ)< -(1/2:ℝ))),one_rpow,Real.zero_rpow (by norm_num : -(1/2:ℝ)+1≠0),sub_zero]
  ring

theorem actual_radial_affine_primitive_sup_lipschitz {eps : ℝ} {F G : ℝ→ℝ}
    (S : SmallRadialAffineState eps F) (T : SmallRadialAffineState eps G)
    (A : eps*radialAffineSourceNorm F≤1/2) (B : eps*radialAffineSourceNorm G≤1/2)
    {t : ℝ} (X : t∈Icc (0:ℝ) 1):
    |radialAffinePrimitive eps F t-radialAffinePrimitive eps G t|≤4*eps*radialAffineSourceNorm (F-G) := by
  let R:=radialAffineChartSlope eps F-radialAffineChartSlope eps G
  let L:=2*eps*radialAffineSourceNorm (F-G)
  have I:IntervalIntegrable R volume 0 1:=(radial_affine_actual_slope_interval_integrable S).sub
    (radial_affine_actual_slope_interval_integrable T)
  have ID:IntegrableOn R (Ioo (0:ℝ) 1) volume:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp I
  have Z:Ioo (0:ℝ) t⊆Ioo (0:ℝ) 1:=Ioo_subset_Ioo_right X.2
  have E0:IntervalIntegrable (radialAffineChartSlope eps F) volume 0 t:=
    (radial_affine_actual_slope_interval_integrable S).mono_set (by
      rw [uIcc_of_le X.1,uIcc_of_le zero_le_one];exact Icc_subset_Icc_right X.2)
  have E1:IntervalIntegrable (radialAffineChartSlope eps G) volume 0 t:=
    (radial_affine_actual_slope_interval_integrable T).mono_set (by
      rw [uIcc_of_le X.1,uIcc_of_le zero_le_one];exact Icc_subset_Icc_right X.2)
  have KI:IntervalIntegrable (fun x:ℝ=>x^(-(1/2:ℝ))) volume 0 1:=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have J:IntervalIntegrable (fun x:ℝ=>L*(1-x)^(-(1/2:ℝ))) volume 0 1:=by
    simpa only [sub_self,sub_zero] using ((KI.comp_sub_left 1).symm).const_mul L
  have JD:IntegrableOn (fun x:ℝ=>L*(1-x)^(-(1/2:ℝ))) (Ioo (0:ℝ) 1) volume:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp J
  have M:=setIntegral_mono_on ID.norm JD measurableSet_Ioo (fun x T0=>actual_radial_affine_slope_difference_envelope S T A B T0)
  rw [radial_affine_primitive_interior_value X,radial_affine_primitive_interior_value X,←intervalIntegral.integral_sub E0 E1]
  change |∫x in (0:ℝ)..t,R x|≤_
  rw [intervalIntegral.integral_of_le X.1,integral_Ioc_eq_integral_Ioo,←Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    ((setIntegral_mono_set ID.norm (ae_of_all _ fun x=>norm_nonneg (R x)) (ae_of_all _ Z)).trans
      (M.trans_eq ((actual_physical_axis_envelope_integral L).trans (by unfold L;ring))))

#print axioms actual_radial_affine_primitive_sup_lipschitz
end AdS4CFT3.DiskQES.Angular
