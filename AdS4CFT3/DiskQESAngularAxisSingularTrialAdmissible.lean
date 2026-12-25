import AdS4CFT3.DiskQESAngularAxisSingularPhysicalTrial
import AdS4CFT3.DiskQESAngularRadialFeedbackSourceNorm
import AdS4CFT3.DiskQESAngularWeakFourierWeightedBounds

/-!
# Genuine physical admissibility of the axis-singular finite-energy trial
The radial trial h=t³(1−t)^(1/4) satisfies the original
physical finite graph contract: actual separately
differentiable interior jets, globally measured true
height and gradients, actual finite physical quadratic
energy against the true disk measure, and literal cubic
vacuum-rim bound. Its axial singularity is permitted by
the physical finite-energy trial definition. Therefore
it genuinely belongs to the complete periodic physical
gradient space and is a valid counterexample to any
global essential scaled-slope bound on that space.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT
local instance : IsFiniteMeasure fullCircleVolume:=by unfold fullCircleVolume;infer_instance

theorem axis_singular_trial_integrable_energy_envelope :
    Integrable (fun x:ℝ×ℝ=>32*(1-x.1)^(-(1/2:ℝ))) diskMeasure := by
  have KI:IntervalIntegrable (fun x:ℝ=>x^(-(1/2:ℝ))) volume 0 1:=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have I:IntervalIntegrable (fun x:ℝ=>32*(1-x)^(-(1/2:ℝ))) volume 0 1:=by
    simpa only [sub_self,sub_zero] using ((KI.comp_sub_left 1).symm).const_mul 32
  have J:Integrable (fun x:ℝ=>32*(1-x)^(-(1/2:ℝ))) RadialChartMeasure:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp I
  exact J.comp_fst fullCircleVolume

theorem axis_singular_trial_weighted_radial_envelope {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    radialWeight t*(graphRadial axisSingularPhysicalTrial t φ)^2≤32*(1-t)^(-(1/2:ℝ)) := by
  rw [axis_singular_radial_trial_energy_density T]
  have A:|axisSingularDerivativeCoefficient t|≤4:=by
    unfold axisSingularDerivativeCoefficient
    exact abs_le.mpr ⟨by linarith only [T.1,T.2],by linarith only [T.1,T.2]⟩
  have B:(axisSingularDerivativeCoefficient t)^2≤16:=by
    have C:=(sq_le_sq₀ (abs_nonneg _) (by norm_num : 0≤(4:ℝ))).mpr A
    norm_num only [sq_abs] at C
    norm_num at C
    exact C
  have T0:t^2≤1:=pow_le_one₀ T.1.le T.2.le
  have P:(1+t)*t^2≤2:=by
    exact (mul_le_mul (show 1+t≤2 by linarith only [T.2]) T0 (sq_nonneg _) (by norm_num)).trans_eq (by ring)
  have M:(1+t)*t^2*(axisSingularDerivativeCoefficient t)^2≤32:=by
    exact (mul_le_mul P B (sq_nonneg _) (by norm_num)).trans_eq (by ring)
  exact mul_le_mul_of_nonneg_right M (rpow_nonneg (sub_nonneg.mpr T.2.le) _)

theorem axis_singular_radial_trial_uv {t : ℝ} (T : t∈Icc (0:ℝ) 1) (φ : ℝ):
    |axisSingularPhysicalTrial t φ|≤t^3 := by
  unfold axisSingularPhysicalTrial axisSingularRadialHeight
  have P:0≤(1-t)^(1/4:ℝ):=rpow_nonneg (sub_nonneg.mpr T.2) _
  rw [abs_of_nonneg (mul_nonneg (pow_nonneg T.1 _) P)]
  exact mul_le_of_le_one_right (pow_nonneg T.1 _)
    (rpow_le_one (sub_nonneg.mpr T.2) (by linarith only [T.1]) (by norm_num))

theorem axis_singular_physical_trial_admissible:PhysicalFiniteGraph axisSingularPhysicalTrial := by
  have R:measuredGraphR axisSingularPhysicalTrial=fun x:ℝ×ℝ=>deriv axisSingularRadialHeight x.1:=rfl
  have A:measuredGraphA axisSingularPhysicalTrial=fun _:ℝ×ℝ=>0:=
    funext fun x=>axis_singular_radial_trial_a x.1 x.2
  have MR:Measurable (measuredGraphR axisSingularPhysicalTrial):=by
    rw [R]
    exact (measurable_deriv axisSingularRadialHeight).comp measurable_fst
  have MA:Measurable (measuredGraphA axisSingularPhysicalTrial):=by rw [A];exact measurable_const
  refine ⟨axis_singular_physical_trial_jets,
    axis_singular_radial_height_continuous.measurable.comp measurable_fst,
    MR.aemeasurable,MA.aemeasurable,?_,⟨1,by norm_num,?_⟩⟩
  · apply axis_singular_trial_integrable_energy_envelope.mono'
    · have P:Measurable (fun x:ℝ×ℝ=>radialWeight x.1):=by unfold radialWeight ang;fun_prop
      have W:Measurable (fun x:ℝ×ℝ=>angularWeight x.1):=by unfold angularWeight ang;fun_prop
      exact (((P.mul (MR.pow_const 2)).add (W.mul (MA.pow_const 2))).div_const 2).aestronglyMeasurable
    · filter_upwards [ae_actual_depth] with x X
      unfold fullQuad
      rw [Real.norm_eq_abs,abs_of_nonneg (quadratic_nonneg (Ioo_subset_Icc_self X) _ _)]
      have E:=axis_singular_trial_weighted_radial_envelope X x.2
      unfold quadratic measuredGraphR measuredGraphA
      rw [axis_singular_radial_trial_a,zero_pow (by norm_num : (2:ℕ)≠0),mul_zero,add_zero]
      have N:0≤32*(1-x.1)^(-(1/2:ℝ)):=by
        exact mul_nonneg (by norm_num) (rpow_nonneg (sub_nonneg.mpr X.2.le) _)
      linarith only [E,N]
  · intro t T φ
    simpa only [one_mul] using axis_singular_radial_trial_uv T φ

theorem axis_singular_physical_trial_periodic:CirclePeriodicGraph axisSingularPhysicalTrial:=fun _ _=>rfl

#print axioms axis_singular_physical_trial_admissible
end AdS4CFT3.DiskQES.Angular
