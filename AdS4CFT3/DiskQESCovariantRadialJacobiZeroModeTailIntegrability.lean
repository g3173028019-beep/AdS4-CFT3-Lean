import AdS4CFT3.DiskQESCovariantRadialJacobiHeightCouplingBound
import AdS4CFT3.DiskQESAngularStateZeroModeHeightBound

/-! # True zero-mode tail divided by degenerate radial weight

For actual L² driving data and a flux equal to its negative
axis tail, the genuine physical weight converts the
sqrt(1−t) tail estimate into an integrable
(1−t)^(-1/2) bound. This is a sharp enough analytic input
for both mixed normal zero-mode heights, without
assuming finite height at the axis from the outset.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem radial_weight_ge_axis_distance {t:ℝ} (T:t∈Ioo (0:ℝ) 1):
    1-t≤radialWeight t:=by
  unfold radialWeight
  apply (le_div_iff₀ (sq_pos_of_pos T.1)).2
  have E:ang t=(1-t)*(1+t):=by unfold ang;ring
  rw [E]
  have A:t^2≤1+t:=by
    have B:=pow_le_one₀ T.1.le T.2.le (n:=2)
    linarith only [B,T.1]
  exact mul_le_mul_of_nonneg_left A (sub_nonneg.mpr T.2.le)

theorem actual_tail_over_radial_weight_bound {P G:ℝ→ℝ}
    (I:MemLp G 2 (volume.restrict (Ioo (0:ℝ) 1)))
    (D:∀t∈Ioo (0:ℝ) 1,P t= -(∫x in t..1,G x)) {t:ℝ} (T:t∈Ioo (0:ℝ) 1):
    |P t/radialWeight t|≤sqrt (∫x in Ioo (0:ℝ) 1,(G x)^2)/sqrt (1-t):=by
  let K:=sqrt (∫x in Ioo (0:ℝ) 1,(G x)^2)
  have A:=physical_state_tail_source_l2_bound I T
  have W:0<radialWeight t:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
  have Z:0<1-t:=sub_pos.mpr T.2
  have Q:0<sqrt (1-t):=sqrt_pos.mpr Z
  rw [D t T,abs_div,abs_neg,abs_of_pos W]
  calc
    _≤ K*sqrt (1-t)/radialWeight t:=div_le_div_of_nonneg_right A W.le
    _≤ K*sqrt (1-t)/(1-t):=
      div_le_div_of_nonneg_left (by unfold K;positivity) Z (radial_weight_ge_axis_distance T)
    _=K/sqrt (1-t):=by
      field_simp [Q.ne',Z.ne']
      rw [sq_sqrt Z.le]

theorem actual_tail_over_radial_weight_integrable {P G:ℝ→ℝ}
    (I:MemLp G 2 (volume.restrict (Ioo (0:ℝ) 1))) (PC:ContinuousOn P (Ioo (0:ℝ) 1))
    (D:∀t∈Ioo (0:ℝ) 1,P t= -(∫x in t..1,G x)):
    IntegrableOn (fun t=>P t/radialWeight t) (Ioo (0:ℝ) 1) volume:=by
  let K:=sqrt (∫x in Ioo (0:ℝ) 1,(G x)^2)
  have KI:IntervalIntegrable (fun t:ℝ=>t^(-(1/2:ℝ))) volume 0 1:=intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have J:IntervalIntegrable (fun t:ℝ=>K*(1-t)^(-(1/2:ℝ))) volume 0 1:=by
    have A:=((KI.comp_sub_left 1).symm).const_mul K
    simpa only [sub_self,sub_zero] using A
  have WC:ContinuousOn radialWeight (Ioo (0:ℝ) 1):=fun t T=>(jacobi_radial_weight_d T).continuousAt.continuousWithinAt
  have C:ContinuousOn (fun t=>P t/radialWeight t) (Ioo (0:ℝ) 1):=
    PC.div WC (fun t T=>(div_pos (ang_pos T) (sq_pos_of_pos T.1)).ne')
  apply ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp J).mono'
    (C.aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
  change |P t/radialWeight t|≤K*(1-t)^(-(1/2:ℝ))
  rw [rpow_neg (sub_nonneg.mpr T.2.le),←sqrt_eq_rpow,←div_eq_mul_inv]
  exact actual_tail_over_radial_weight_bound I D T

theorem physical_bounded_mul_integrable {f b:ℝ→ℝ} (I:IntegrableOn f (Ioo (0:ℝ) 1) volume)
    (M:Measurable b) {C:ℝ} (B:∀t∈Ioo (0:ℝ) 1,‖b t‖≤C):
    IntegrableOn (fun t=>b t*f t) (Ioo (0:ℝ) 1) volume:=by
  apply (I.norm.const_mul C).mono' (M.aestronglyMeasurable.mul I.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
  change ‖b t*f t‖≤C*‖f t‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (B t T) (norm_nonneg _)

#print axioms actual_tail_over_radial_weight_integrable
end AdS4CFT3.DiskQES.Covariant
