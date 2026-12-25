import AdS4CFT3.DiskQESAngularRegularInverseAxisTrace
import AdS4CFT3.DiskQESAngularRegularPrimitiveRimQuadratic

/-! # Genuine uniform scaled-slope bound for regular finite-energy inverse fields

C¹ periodic angular inverse slopes that have actual finite weighted
L² energy must vanish at the axis. A bounded ordinary radial
derivative then implies |A(t,φ)|≤M(1−t). Thus the singular factor
A²/(1−t²) in the true dimensionless area slope is uniformly bounded;
the radial term (1−t²)R² is uniformly bounded by compactness.
The bound is solution-specific, not a global coercivity or smoothness
claim for the full variational class.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem actual_regular_periodic_field_globally_bounded {R : ℝ×ℝ→ℝ} (C : Continuous R)
    (P : CirclePeriodicGraph (compactChartGraph R)):
    ∃m≥0,∀t∈Icc (0:ℝ) 1,∀φ:ℝ,|R (t,φ)|≤m := by
  obtain ⟨m,H⟩:=(isCompact_Icc.prod (isCompact_Icc (a:=(0:ℝ)) (b:=2*π))).exists_bound_of_continuousOn C.continuousOn
  refine ⟨max 0 m,le_max_left _ _,?_⟩
  intro t T φ
  obtain ⟨n,N,_⟩:=existsUnique_add_zsmul_mem_Ioc two_pi_pos φ (0:ℝ)
  have N0:φ+n • (2*π)∈Icc (0:ℝ) (2*π):=Ioc_subset_Icc_self (by simpa only [zero_add] using N)
  have Q:Function.Periodic (fun θ:ℝ=>R (t,θ)) (2*π):=fun θ=>P t θ
  have B:=H (t,φ+n • (2*π)) ⟨T,N0⟩
  have E:R (t,φ+n • (2*π))=R (t,φ):=(Q.zsmul n) φ
  rw [Real.norm_eq_abs,E] at B
  exact B.trans (le_max_right _ _)

theorem actual_regular_axis_zero_field_linear_bound {A : ℝ×ℝ→ℝ} (C : ContDiff ℝ 1 A)
    (P : CirclePeriodicGraph (compactChartGraph A)) (Z : ∀φ,A (1,φ)=0):
    ∃m≥0,∀t∈Icc (0:ℝ) 1,∀φ:ℝ,|A (t,φ)|≤m*(1-t) := by
  obtain ⟨m,M,K⟩:=actual_regular_radial_partial_globally_bounded C P
  refine ⟨m,M,?_⟩
  intro t T φ
  by_cases X:t=1
  · rw [X,Z,abs_zero,sub_self,mul_zero]
  have H:ContinuousOn (fun s:ℝ=>A (s,φ)) (Icc t 1):=(C.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
  have D:DifferentiableOn ℝ (fun s:ℝ=>A (s,φ)) (Ioo t 1):=
    fun s _=>(actual_chart_radial_hasDerivAt C s φ).differentiableAt.differentiableWithinAt
  have T0:t<1:=lt_of_le_of_ne T.2 X
  obtain ⟨v,V,W⟩:=exists_deriv_eq_slope (fun s:ℝ=>A (s,φ)) T0 H D
  rw [actual_chart_radial_partial_of_c1 C (v,φ),Z,zero_sub] at W
  have B:=K v ⟨T.1.trans V.1.le,V.2.le⟩ φ
  rw [W,abs_div,abs_neg,abs_of_pos (sub_pos.mpr T0)] at B
  exact (div_le_iff₀ (sub_pos.mpr T0)).mp B

theorem actual_regular_inverse_scaled_square_uniform_bound {u : DiskEnergyHilbert} {R A : ℝ×ℝ→ℝ}
    (CR : Continuous R) (CA : ContDiff ℝ 1 A)
    (PR : CirclePeriodicGraph (compactChartGraph R)) (PA : CirclePeriodicGraph (compactChartGraph A))
    (RR : weakPhysicalUnweightedRadial u=ᵐ[diskMeasure] R)
    (RA : weakPhysicalUnweightedAngular u=ᵐ[diskMeasure] A):
    ∃m≥0,∀ᵐx ∂diskMeasure,x.1^2*((u 0 x)^2+(u 1 x)^2)≤m := by
  obtain ⟨r,R0,KR⟩:=actual_regular_periodic_field_globally_bounded CR PR
  obtain ⟨a,A0,KA⟩:=actual_regular_axis_zero_field_linear_bound CA PA
    (actual_regular_inverse_angular_axis_zero CA.continuous PA RA)
  refine ⟨r^2+a^2,by positivity,?_⟩
  filter_upwards [RR,RA,ae_actual_depth] with x Y V T
  have P:0<radialWeight x.1:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
  have Q:0<angularWeight x.1:=one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (ang_pos T))
  have Y0:(u 0 x)^2=radialWeight x.1*(R x)^2:=by
    rw [←Y];unfold weakPhysicalUnweightedRadial
    rw [div_pow,sq_sqrt P.le];field_simp [P.ne']
  have V0:(u 1 x)^2=angularWeight x.1*(A x)^2:=by
    rw [←V];unfold weakPhysicalUnweightedAngular
    rw [div_pow,sq_sqrt Q.le];field_simp [Q.ne']
  have B:(R x)^2≤r^2:=by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) R0).mpr (KR x.1 (Ioo_subset_Icc_self T) x.2)
  have C:(A x)^2≤a^2*(1-x.1)^2:=by
    have W:0≤a*(1-x.1):=mul_nonneg A0 (sub_nonneg.mpr T.2.le)
    simpa only [sq_abs,mul_pow] using (sq_le_sq₀ (abs_nonneg _) W).mpr (KA x.1 (Ioo_subset_Icc_self T) x.2)
  have T0:0<ang x.1:=ang_pos T
  have U:ang x.1≤1:=by unfold ang;linarith only [sq_nonneg x.1]
  have E:x.1^2*(radialWeight x.1*(R x)^2+angularWeight x.1*(A x)^2)=
      ang x.1*(R x)^2+(A x)^2/ang x.1:=by
    unfold radialWeight angularWeight
    field_simp [T.1.ne',T0.ne']
  have L:ang x.1*(R x)^2≤r^2:=by
    exact (mul_le_mul_of_nonneg_left B T0.le).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right U (sq_nonneg r))
  have W:(A x)^2/ang x.1≤a^2:=by
    apply (div_le_iff₀ T0).mpr
    apply C.trans
    have X:(1-x.1)^2≤ang x.1:=by
      unfold ang
      nlinarith only [mul_nonneg T.1.le (sub_nonneg.mpr T.2.le)]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left X (sq_nonneg a)
  rw [Y0,V0,E]
  linarith only [L,W]

#print axioms actual_regular_inverse_scaled_square_uniform_bound
end AdS4CFT3.DiskQES.Angular
