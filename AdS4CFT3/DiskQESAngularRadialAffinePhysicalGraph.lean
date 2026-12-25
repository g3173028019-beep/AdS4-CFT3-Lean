import AdS4CFT3.DiskQESAngularRadialAffinePrimitive
import AdS4CFT3.DiskQESAngularFinitePhysicalGraph

/-!
# Actual small-source nonperturbative radial physical graph
The exact inverse-current primitive is an actual admissible
physical finite graph: separately differentiable interior
jets, measured actual weighted gradient, finite quadratic
energy, periodicity, genuine cubic conformal height and
finite continuous axis. Thus its projection into the
complete physical energy space is represented by an actual
strong interior graph, not merely a formal radial function.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT
local instance : IsFiniteMeasure diskMeasure:=by unfold diskMeasure;infer_instance

def radialAffinePhysicalGraph (eps : ℝ) (F : ℝ→ℝ) (t _φ : ℝ):ℝ :=
  radialAffinePrimitive eps F t

theorem radial_affine_graph_radial {eps : ℝ} {F : ℝ→ℝ} (S : SmallRadialAffineState eps F)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    graphRadial (radialAffinePhysicalGraph eps F) t φ=radialAffineChartSlope eps F t := by
  rw [radial_affine_chart_slope_interior T]
  exact (radial_affine_primitive_derivative S T).deriv

theorem radial_affine_graph_angular (eps : ℝ) (F : ℝ→ℝ) (t φ : ℝ):
    graphAngular (radialAffinePhysicalGraph eps F) t φ=0:=deriv_const _ _

theorem radial_affine_graph_periodic (eps : ℝ) (F : ℝ→ℝ):
    CirclePeriodicGraph (radialAffinePhysicalGraph eps F):=fun _ _=>rfl

theorem radial_affine_graph_jets {eps : ℝ} {F : ℝ→ℝ} (S : SmallRadialAffineState eps F):
    InteriorGraphJets (radialAffinePhysicalGraph eps F) := by
  constructor
  · intro t T φ
    exact (radial_affine_primitive_derivative S T).differentiableAt
  · intro t T φ
    exact differentiableAt_const _
  · intro t T φ
    apply (radial_affine_nonlinear_slope_differentiable S T).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    rw [radial_affine_graph_radial S X,radial_affine_chart_slope_interior X]
  · intro t T φ
    exact (differentiableAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      (Eventually.of_forall fun x=>radial_affine_graph_angular eps F x φ)
  · intro t T φ
    exact (differentiableAt_const (c:=radialAffineChartSlope eps F t)).congr_of_eventuallyEq
      (Eventually.of_forall fun x=>radial_affine_graph_radial S T x)
  · intro t T φ
    exact (differentiableAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      (Eventually.of_forall fun x=>radial_affine_graph_angular eps F t x)

theorem radial_affine_graph_quad_exact {eps : ℝ} {F : ℝ→ℝ} (S : SmallRadialAffineState eps F)
    {x : ℝ×ℝ} (X : x.1∈Ioo (0:ℝ) 1):
    fullQuad (measuredGraphR (radialAffinePhysicalGraph eps F)) (measuredGraphA (radialAffinePhysicalGraph eps F)) x=
      radialWeight x.1*(radialAffineChartSlope eps F x.1)^2/2 := by
  unfold fullQuad quadratic measuredGraphR measuredGraphA
  rw [radial_affine_graph_radial S X,radial_affine_graph_angular]
  simp

theorem radial_affine_graph_physical {eps : ℝ} {F : ℝ→ℝ} (S : SmallRadialAffineState eps F):
    PhysicalFiniteGraph (radialAffinePhysicalGraph eps F) := by
  let h:=radialAffinePhysicalGraph eps F
  let L:=radialAffineSlopeEnergyScale eps F
  have L0:0≤L:=radial_affine_slope_energy_scale_nonneg S
  have R:measuredGraphR h=ᵐ[diskMeasure] (fun x=>radialAffineChartSlope eps F x.1):=by
    filter_upwards [ae_actual_depth] with x X
    exact radial_affine_graph_radial S X x.2
  have A:measuredGraphA h=fun _=>0:=funext fun x=>radial_affine_graph_angular eps F x.1 x.2
  have M1:AEMeasurable (measuredGraphR h) diskMeasure:=
    ((radial_affine_chart_slope_measurable S).comp measurable_fst).aemeasurable.congr R.symm
  have M2:AEMeasurable (measuredGraphA h) diskMeasure:=by rw [A];exact aemeasurable_const
  have Q:Integrable (fullQuad (measuredGraphR h) (measuredGraphA h)) diskMeasure:=by
    apply (integrable_const (L^2/2)).mono'
    · have W:AEMeasurable (fun x:ℝ×ℝ=>radialWeight x.1) diskMeasure:=(by unfold radialWeight ang;fun_prop : Measurable (fun x:ℝ×ℝ=>radialWeight x.1)).aemeasurable
      have V:AEMeasurable (fun x:ℝ×ℝ=>angularWeight x.1) diskMeasure:=(by unfold angularWeight ang;fun_prop : Measurable (fun x:ℝ×ℝ=>angularWeight x.1)).aemeasurable
      exact ((((W.mul (M1.pow_const (2:ℕ))).add (V.mul (M2.pow_const (2:ℕ)))).div_const 2)).aestronglyMeasurable
    · filter_upwards [ae_actual_depth] with x X
      have J:0≤fullQuad (measuredGraphR h) (measuredGraphA h) x:=quadratic_nonneg (Ioo_subset_Icc_self X) _ _
      rw [Real.norm_of_nonneg J,radial_affine_graph_quad_exact S X]
      have K:=radial_affine_actual_slope_energy_bound S X
      have W:x.1^2≤1:=pow_le_one₀ X.1.le X.2.le
      change radialWeight x.1*(radialAffineChartSlope eps F x.1)^2/2≤L^2/2
      change radialWeight x.1*(radialAffineChartSlope eps F x.1)^2≤L^2*x.1^2 at K
      exact div_le_div_of_nonneg_right (K.trans (by simpa using mul_le_mul_of_nonneg_left W (sq_nonneg L))) (by norm_num)
  exact ⟨radial_affine_graph_jets S,(radial_affine_primitive_continuous S).measurable.comp measurable_fst,
    M1,M2,Q,⟨16*L,mul_nonneg (by norm_num) L0,fun t T φ=>radial_affine_primitive_uv_bound S T⟩⟩

#print axioms radial_affine_graph_physical
end AdS4CFT3.DiskQES.Angular
