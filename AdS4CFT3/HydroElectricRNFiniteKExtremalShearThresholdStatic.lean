import AdS4CFT3.HydroElectricRNFiniteKExtremalShearThresholdUniform
/-!
# True static shear threshold field and its unique zero-frequency normalization

The exact horizon-unit static shear field is Z(x)=1−x.
Substituting it into the true threshold integral gives −x,
by an ordinary integration by parts with vanishing
p·depth-gap boundary term at the double horizon. Thus the
actual selected all-frequency shear master converges to
that static field uniformly in radius as s→0, not to an
arbitrary static second branch.
-/
noncomputable section
set_option maxHeartbeats 280000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.Extremal
open AdS4CFT3.Scalar.Thermal Jost

def shearStaticSeed (x:ℝ):ℂ:=1-(x:ℂ)
def shearStaticPrimitive (x y:ℝ):ℂ:= -(p 3 y:ℂ)*(opticalGap x y:ℂ)-(y:ℂ)

lemma shear_static_seed_continuous:Continuous shearStaticSeed:=by unfold shearStaticSeed;fun_prop
lemma static_shear_load_derivative (x:ℝ):
    load 3 0 (c0 3) x*shearStaticSeed x=(fp 3 (1-x):ℂ):=by
  rw [homogeneous_shear_load]
  unfold shearStaticSeed fp
  push_cast
  ring

lemma shear_static_gap_deriv {x y:ℝ} (X:x∈Ioc 0 1) (Y:y∈Ioo 0 x):
    HasDerivAt (opticalGap x) (-1/p 3 y) y:=by
  have U:y∈Ioc (0:ℝ) 1:=⟨Y.1,Y.2.le.trans X.2⟩
  apply ((reverse_depth_derivative U).sub_const (depth 3 (1-x))).congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds Y.2] with v V
  simp [opticalGap,max_eq_left (show v<x from V).le]

lemma shear_static_primitive_deriv {x y:ℝ} (X:x∈Ioc 0 1) (Y:y∈Ioo 0 x):
    HasDerivAt (shearStaticPrimitive x)
      (thresholdDriving 0 (shearFactor*shearStaticSeed) x y) y:=by
  have U:y∈Ioc (0:ℝ) 1:=⟨Y.1,Y.2.le.trans X.2⟩
  have R:HasDerivAt (fun v:ℝ=>(v:ℂ)) 1 y:=Complex.ofRealCLM.hasDerivAt
  apply ((((pD 3 y).ofReal_comp.neg).fun_mul ((shear_static_gap_deriv X Y).ofReal_comp)).fun_sub R).congr_deriv
  unfold thresholdDriving
  simp only [opticalThresholdKernel,if_pos U,threshold_kernel_zero_frequency,Pi.mul_apply,Pi.neg_apply]
  have F:opticalPartnerLoad y*(shearFactor y*shearStaticSeed y)=(fp 3 (1-y):ℂ):=by
    rw [←mul_assoc,shear_load_factor ⟨U.1.le,U.2⟩,static_shear_load_derivative]
  rw [mul_assoc,F]
  push_cast
  field_simp [ext_p_nonzero U]
  ring

lemma shear_static_primitive_zero {x:ℝ} (X:x∈Ioc 0 1):
    Tendsto (shearStaticPrimitive x) (𝓝[>](0:ℝ)) (𝓝 0):=by
  apply squeeze_zero_norm' (a:=fun y=>7*y)
  · filter_upwards [Ioo_mem_nhdsGT X.1] with y Y
    have U:y∈Ioc (0:ℝ) 1:=⟨Y.1,Y.2.le.trans X.2⟩
    have P:0<p 3 y:=ext_f_pos (reverse_chart U)
    obtain ⟨A,B⟩:=optical_gap_bound ⟨X.1.le,X.2⟩ U
    have P6:p 3 y≤6*y^2:=by simpa [p] using ext_f_upper (reverse_chart U)
    unfold shearStaticPrimitive
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_neg,Complex.norm_real,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos P,abs_of_nonneg A,abs_of_pos Y.1]
    calc
      _≤6*y^2*(1/y)+y:=add_le_add (mul_le_mul P6 B A (by positivity)) le_rfl
      _=7*y:=by field_simp [Y.1.ne'];ring
  · have T:Tendsto id (𝓝[>](0:ℝ)) (𝓝 (0:ℝ)):=tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using T.const_mul 7

lemma shear_static_primitive_upper {x:ℝ} (X:x∈Ioc 0 1):
    Tendsto (shearStaticPrimitive x) (𝓝[<]x) (𝓝 (-(x:ℂ))) :=by
  have C:ContinuousOn (shearStaticPrimitive x) (Ioc 0 1):=by
    unfold shearStaticPrimitive
    have P:ContinuousOn (fun y:ℝ=>(p 3 y:ℂ)) (Ioc 0 1):=fun y _=>(pD 3 y).ofReal_comp.continuousAt.continuousWithinAt
    exact (P.neg.mul (Complex.continuous_ofReal.comp_continuousOn (optical_gap_in_y_continuous ⟨X.1.le,X.2⟩))).sub
      Complex.continuous_ofReal.continuousOn
  have V:shearStaticPrimitive x x=-(x:ℂ):=by simp [shearStaticPrimitive,opticalGap]
  rw [←V]
  apply (C x X).mono_of_mem_nhdsWithin
  filter_upwards [Ioo_mem_nhdsLT X.1] with v V
  exact ⟨V.1,V.2.le.trans X.2⟩

theorem true_shear_static_threshold_action {x:ℝ} (X:x∈Icc 0 1):
    shearThresholdAction 0 shearStaticSeed x= -(x:ℂ):=by
  rcases X.1.eq_or_lt with e|e
  · subst x;simp
  have U:x∈Ioc (0:ℝ) 1:=⟨e,X.2⟩
  have S:(0:ℂ)∈closedRight:=by simp [closedRight]
  unfold shearThresholdAction
  rw [threshold_action_truncate S (shear_factor_continuous.mul shear_static_seed_continuous) X]
  have I:=threshold_driving_integrable S (shear_factor_continuous.mul shear_static_seed_continuous) X X.1 le_rfl X.2
  have A:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto e
    (fun y Y=>shear_static_primitive_deriv U Y) I (shear_static_primitive_zero U) (shear_static_primitive_upper U)
  simpa using A

theorem true_shear_static_threshold_solution:ShearThresholdSolves 0 1 shearStaticSeed:=by
  refine ⟨shear_static_seed_continuous,?_⟩
  intro x X
  rw [true_shear_static_threshold_action X]
  unfold shearStaticSeed
  ring

theorem actual_extremal_shear_threshold_static:
    EqOn (shearThresholdSelected 1 0) shearStaticSeed (Icc 0 1):=
  shear_threshold_solution_unique 0 (by simp [closedRight])
    (shear_threshold_selected_spec 1 (by simp [closedRight])) true_shear_static_threshold_solution

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
