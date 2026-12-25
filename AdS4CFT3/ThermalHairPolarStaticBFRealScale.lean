import AdS4CFT3.ThermalHairPolarStaticActualEndTraces
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Actual BF scale and automatic ordinary scalar falloff in static Dirichlet data

The weight is r sqrt(r), equal to r^(3/2) on the exterior. For a
zero logarithmic source, the scalar finite remainder tends to β.
The ordinary rφ trace and the Π/r² trace then tend to zero; neither
is an independent UV hypothesis in the source-free static theorem.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.StaticCore
open Complex Set Filter Real
open scoped Topology ComplexConjugate

def actualLog (μ r : ℝ):ℂ:=Real.log (r/μ)
def actualWeight (r : ℝ):ℂ:=r*Real.sqrt r

theorem actual_scale {μ : ℝ} (mp : 0<μ): LogScale (actualLog μ) actualWeight:=by
  have l:Tendsto (fun r=>Real.log (r/μ)) atTop atTop:=Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const mp)
  constructor
  · exact (l.eventually (eventually_ne_atTop 0)).mono (fun r h=>ofReal_ne_zero.mpr h)
  · have H:=tendsto_inv_atTop_zero.comp l
    simpa [actualLog,Function.comp_def,Complex.ofReal_inv] using Complex.continuous_ofReal.continuousAt.tendsto.comp H
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    have e:(r*Real.sqrt r)^2=r^3:=by rw [mul_pow,Real.sq_sqrt rp.le];ring
    simpa only [actualWeight,Complex.ofReal_pow,Complex.ofReal_mul] using congrArg (fun x : ℝ=>(x:ℂ)) e

theorem actual_weight_real : ∀ᶠ r in atTop,conj (actualWeight r)=actualWeight r:=by
  filter_upwards with r;dsimp [actualWeight];rw [map_mul,conj_ofReal,conj_ofReal]

theorem actual_weight_ratio:Tendsto (fun r : ℝ=>(r:ℂ)/actualWeight r) atTop (𝓝 0):=by
  have X:Tendsto (fun r : ℝ=>Real.sqrt r) atTop atTop:=Real.tendsto_sqrt_atTop
  have Q:=tendsto_inv_atTop_zero.comp X
  have E:Tendsto (fun r : ℝ=>(Real.sqrt r:ℂ)⁻¹) atTop (𝓝 0):=by
    simpa [Function.comp_def,Complex.ofReal_inv] using Complex.continuous_ofReal.continuousAt.tendsto.comp Q
  apply E.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r h
  dsimp [actualWeight];field_simp [Complex.ofReal_ne_zero.mpr h.ne',Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr h).ne']

theorem zero_BF_source_unscaled {μ : ℝ} (mp : 0<μ) {s : ℝ→ℂ} {u : ℝ→State} {β : ℂ}
    (H : BFTrace (actualLog μ) actualWeight s u 0 β) :
    Tendsto (fun r : ℝ=>(r:ℂ)*(u r).matter) atTop (𝓝 0):=by
  have A:Tendsto (scalarX actualWeight u) atTop (𝓝 β):=by simpa only [mul_zero,sub_zero] using H.finite
  apply (show Tendsto (fun r : ℝ=>(r:ℂ)/actualWeight r*scalarX actualWeight u r) atTop (𝓝 0) by
    simpa using actual_weight_ratio.mul A).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r h
  dsimp [actualWeight,scalarX];field_simp [Complex.ofReal_ne_zero.mpr h.ne',Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr h).ne']

theorem real_dirichlet_metric_trace {μ : ℝ} (mp : 0<μ) {d s Z p b : ℝ→ℂ} {u : ℝ→State} {h β : ℂ}
    (G : Falloff d s Z p b) (N : BFTrace (actualLog μ) actualWeight s u 0 β)
    (size : Tendsto (fun r=>(u r).area) atTop (𝓝 0))
    (lapse : Tendsto (fun r : ℝ=>(r:ℂ)*(u r).lapse) atTop (𝓝 h)):
    MetricUV u 0 h:=
  actual_metric_data G (actual_scale mp) N actual_weight_ratio (zero_BF_source_unscaled mp N) size lapse

#print axioms actual_scale
#print axioms real_dirichlet_metric_trace
end AdS4CFT3.Scalar.Thermal.Polar.StaticCore
