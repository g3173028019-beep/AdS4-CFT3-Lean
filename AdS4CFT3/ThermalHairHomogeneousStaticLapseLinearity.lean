import AdS4CFT3.ThermalHairHomogeneousActualStaticMetric
import AdS4CFT3.ThermalHairHomogeneousStaticForcedLinearity

/-!
# Genuine normalized static metric lapse depends linearly on both controls

The scalar master has exactly two independent regular
tip data. The physical lapse-gradient constraint is
linear, and its boundary-time normalization removes
the remaining additive constant. Thus the horizon
lapse of any actual metric solution is precisely the
linear combination of the two independently normalized
lapse columns. This remains true even where the static
Robin source map is singular.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem static_scalar_exterior_derivative_eq {R:ℝ} {v w:ℝ→ℂ}
    (V:∀r>R,DifferentiableAt ℝ v r) (E:EqOn v w (Ici R)) {r:ℝ} (hr:R<r):
    deriv v r=deriv w r:=by
  have D:HasDerivAt w (deriv v r) r:=by
    apply (V r hr).hasDerivAt.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact (E (mem_Ici.mpr (show R<t from ht).le)).symm
  exact D.deriv.symm

theorem ActualStaticMetricSolution.actual_static_lapse_linear
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    {a J α β uH αa βa ua αJ βJ uJ:ℂ} {v ρ h ρa q ρJ:ℝ→ℂ}
    (V:ActualStaticMetricSolution P a J α β uH v ρ)
    (H:ActualStaticMetricSolution P 1 0 αa βa ua h ρa)
    (Q:ActualStaticMetricSolution P 0 1 αJ βJ uJ q ρJ):
    EqOn ρ (staticScalarCombine a J ρa ρJ) (Ioi P.R)∧
      ρ P.R=a*ρa P.R+J*ρJ P.R:=by
  have E:=A.actual_static_forced_two_basis B T V.scalar H.scalar Q.scalar
  have L(r:ℝ)(hr:P.R<r):HasDerivAt (staticScalarCombine a J ρa ρJ)
      (2*(P.g:ℂ)*(r:ℂ)*realLift P.p r*deriv v r) r:=by
    have D:=static_scalar_exterior_derivative_eq V.scalar.field E hr
    rw [(staticScalarCombine_derivative a J H.scalar.field Q.scalar.field hr).deriv] at D
    apply (((H.constraints.density r hr).const_mul a).fun_add
      ((Q.constraints.density r hr).const_mul J)).congr_deriv
    rw [D]
    ring
  have UV:Tendsto (staticScalarCombine a J ρa ρJ) atTop (𝓝 0):=by
    have E:=(H.lapseUV.const_mul a).add (Q.lapseUV.const_mul J)
    simp only [mul_zero,add_zero] at E
    exact E.congr' (Eventually.of_forall (fun _=>rfl))
  have Same:=normalized_radial_primitive_unique V.constraints.density L V.lapseUV UV
  have C:Continuous (staticScalarCombine a J ρa ρJ):=
    (H.lapseCont.const_mul a).add (Q.lapseCont.const_mul J)
  have T1:Tendsto ρ (𝓝[>]P.R) (𝓝 (ρ P.R)):=V.lapseCont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have T2:Tendsto (staticScalarCombine a J ρa ρJ) (𝓝[>]P.R)
      (𝓝 (staticScalarCombine a J ρa ρJ P.R)):=C.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨Same,?_⟩
  exact tendsto_nhds_unique T1 (T2.congr' (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (Same hr).symm))

#print axioms ActualStaticMetricSolution.actual_static_lapse_linear
end AdS4CFT3.Scalar.Thermal.Homogeneous
