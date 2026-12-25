import AdS4CFT3.DiskQESCovariantRadialSmallActualSolution

/-! # Literal finite-energy radial graph from a differentiable weighted slope

This general physical realization accepts an arbitrary actual
continuous radial slope, differentiable in the open interval,
with the genuine UV normalizable estimate |p(t)|≤M t².
The resulting anchored radial graph has the required physical
jet differentiability, finite quadratic energy, angular
periodicity, closed-axis continuity and actual cubic UV bound.
It is reusable for both spatial and temporal radial profiles.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

local instance : IsFiniteMeasure diskMeasure:=by unfold diskMeasure;infer_instance

def radialClosedPrimitiveGraph (f : RadialClosedHeight) (t _φ : ℝ):ℝ :=
  radialClosedHeightExtension (radialClosedPrefix f) t

theorem radial_closed_prefix_pointwise_bound (f : RadialClosedHeight) {M : ℝ} (M0 : 0≤M)
    (F : ∀t:RadialClosedChart,|f t|≤M*(t:ℝ)^2) {t : ℝ} (T : t∈Icc (0:ℝ) 1):
    |radialClosedHeightExtension (radialClosedPrefix f) t|≤M*t^3/3 := by
  have C:=radial_closed_height_extension_continuous f
  have E:∀s∈Icc (0:ℝ) t,‖radialClosedHeightExtension f s‖≤M*s^2:=by
    intro s S
    have S0:s∈Icc (0:ℝ) 1:=⟨S.1,S.2.trans T.2⟩
    rw [radial_closed_height_extension_eq f S0,Real.norm_eq_abs]
    exact F ⟨s,S0⟩
  have V:=intervalIntegral.integral_mono_on (μ:=volume) T.1 (C.norm.intervalIntegrable 0 t)
    ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 t) E
  rw [radial_closed_height_extension_eq _ T]
  change |∫s in (0:ℝ)..t,radialClosedHeightExtension f s|≤M*t^3/3
  rw [←Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_integral_norm T.1).trans (V.trans ?_)
  change (∫s:ℝ in 0..t,M*s^2)≤_
  rw [intervalIntegral.integral_const_mul,integral_pow]
  norm_num
  ring_nf
  exact le_rfl

theorem radial_closed_primitive_radial (f : RadialClosedHeight) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    graphRadial (radialClosedPrimitiveGraph f) t φ=radialClosedHeightExtension f t :=
  (radial_closed_prefix_derivative f T).deriv

theorem radial_closed_primitive_angular (f : RadialClosedHeight) (t φ : ℝ):
    graphAngular (radialClosedPrimitiveGraph f) t φ=0:=deriv_const _ _

theorem radial_closed_primitive_graph_jets (f : RadialClosedHeight)
    (D:∀t∈Ioo (0:ℝ) 1,DifferentiableAt ℝ (radialClosedHeightExtension f) t):
    InteriorGraphJets (radialClosedPrimitiveGraph f) := by
  constructor
  · intro t T φ;exact (radial_closed_prefix_derivative f T).differentiableAt
  · intro t T φ;exact differentiableAt_const _
  · intro t T φ
    apply (D t T).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with s S
    exact radial_closed_primitive_radial f S φ
  · intro t T φ
    exact (differentiableAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      (Eventually.of_forall fun s=>radial_closed_primitive_angular f s φ)
  · intro t T φ
    exact (differentiableAt_const (c:=radialClosedHeightExtension f t)).congr_of_eventuallyEq
      (Eventually.of_forall fun s=>radial_closed_primitive_radial f T s)
  · intro t T φ
    exact (differentiableAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      (Eventually.of_forall fun s=>radial_closed_primitive_angular f t s)

theorem radial_closed_primitive_finite_physical_graph (f : RadialClosedHeight) {M : ℝ} (M0 : 0≤M)
    (F : ∀t:RadialClosedChart,|f t|≤M*(t:ℝ)^2)
    (D:∀t∈Ioo (0:ℝ) 1,DifferentiableAt ℝ (radialClosedHeightExtension f) t):
    PhysicalFiniteGraph (radialClosedPrimitiveGraph f) := by
  let h:=radialClosedPrimitiveGraph f
  have R:measuredGraphR h=ᵐ[diskMeasure] (fun x=>radialClosedHeightExtension f x.1):=by
    filter_upwards [ae_actual_depth] with x X
    exact radial_closed_primitive_radial f X x.2
  have A:measuredGraphA h=fun _=>0:=funext fun x=>radial_closed_primitive_angular f x.1 x.2
  have M1:AEMeasurable (measuredGraphR h) diskMeasure:=
    ((radial_closed_height_extension_continuous f).measurable.comp measurable_fst).aemeasurable.congr R.symm
  have M2:AEMeasurable (measuredGraphA h) diskMeasure:=by rw [A];exact aemeasurable_const
  have Q:Integrable (fullQuad (measuredGraphR h) (measuredGraphA h)) diskMeasure:=by
    apply (integrable_const (M^2/2)).mono'
    · have W:AEMeasurable (fun x:ℝ×ℝ=>radialWeight x.1) diskMeasure:=(by unfold radialWeight ang;fun_prop : Measurable (fun x:ℝ×ℝ=>radialWeight x.1)).aemeasurable
      have V:AEMeasurable (fun x:ℝ×ℝ=>angularWeight x.1) diskMeasure:=(by unfold angularWeight ang;fun_prop : Measurable (fun x:ℝ×ℝ=>angularWeight x.1)).aemeasurable
      exact ((((W.mul (M1.pow_const (2:ℕ))).add (V.mul (M2.pow_const (2:ℕ)))).div_const 2)).aestronglyMeasurable
    · filter_upwards [ae_actual_depth] with x X
      have J:0≤fullQuad (measuredGraphR h) (measuredGraphA h) x:=quadratic_nonneg (Ioo_subset_Icc_self X) _ _
      rw [Real.norm_of_nonneg J,A]
      have X0:=Ioo_subset_Icc_self X
      have E:|radialClosedHeightExtension f x.1|≤M*x.1^2:=by
        rw [radial_closed_height_extension_eq _ X0]
        exact F ⟨x.1,X0⟩
      have E0:(radialClosedHeightExtension f x.1)^2≤(M*x.1^2)^2:=by
        rw [←sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) E 2
      have W0:0≤radialWeight x.1:=div_nonneg (ang_pos X).le (sq_nonneg _)
      have W1:radialWeight x.1*(M*x.1^2)^2≤M^2:=by
        unfold radialWeight
        have T2:x.1^2≤1:=by simpa using pow_le_pow_left₀ X.1.le X.2.le 2
        have T0:ang x.1≤1:=by unfold ang;linarith only [sq_nonneg x.1]
        have T3:ang x.1*x.1^2≤1:=by
          nlinarith only [mul_le_mul T0 T2 (sq_nonneg x.1) zero_le_one]
        calc
          ang x.1/x.1^2*(M*x.1^2)^2=M^2*(ang x.1*x.1^2):=by field_simp [X.1.ne'] <;> ring
          _≤M^2:=by nlinarith only [mul_le_mul_of_nonneg_left T3 (sq_nonneg M)]
      have E1:measuredGraphR h x=radialClosedHeightExtension f x.1:=radial_closed_primitive_radial f X x.2
      unfold fullQuad quadratic
      rw [E1]
      simp only [zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero]
      exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left E0 W0).trans W1) (by norm_num)
  exact ⟨radial_closed_primitive_graph_jets f D,
    (radial_closed_height_extension_continuous (radialClosedPrefix f)).measurable.comp measurable_fst,
    M1,M2,Q,⟨M/3,by positivity,fun t T φ=>by
      change |radialClosedHeightExtension (radialClosedPrefix f) t|≤M/3*t^3
      exact (radial_closed_prefix_pointwise_bound f M0 F T).trans_eq (by ring)⟩⟩

#print axioms radial_closed_primitive_finite_physical_graph
end AdS4CFT3.DiskQES.Covariant
