import AdS4CFT3.ThermalHairJostKernel
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Holomorphic parameter integrals with an oscillatory radial endpoint

This is the local operator lemma for iterating the optical Jost map.
Separate radial measurability is sufficient; there is no joint
differentiability assumption at the missing black-hole horizon.
A Cauchy estimate on a smaller frequency disk controls the derivative
uniformly, and measurable difference quotients supply its radial
measurability.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Jost
open Set Filter MeasureTheory Metric
open scoped Topology Interval

lemma spectral_derivative_measurable {a b : ℝ} {F : ℂ→ℝ→ℂ} {U : Set ℂ} (ab : a≤b) (hU : IsOpen U)
    (m : ∀ z∈U,Measurable (F z)) (D : ∀ t∈Ioc a b,DifferentiableOn ℂ (fun z=>F z t) U) {v : ℂ} (V : v∈U) :
    AEStronglyMeasurable (fun t=>deriv (fun z=>F z t) v) (volume.restrict (uIoc a b)) := by
  classical
  rw [uIoc_of_le ab]
  let q (z : ℂ) (t : ℝ):=if z∈U then (F z t-F v t)/(z-v) else 0
  apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠]v) (f:=q)
  · intro z; by_cases hz:z∈U
    · simpa only [q,if_pos hz,Pi.sub_apply] using (((m z hz).sub (m v V)).div_const (z-v)).aestronglyMeasurable
    · simp only [q,if_neg hz]; exact aestronglyMeasurable_const
  · filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc a b) measurableSet_Ioc] with t e
    apply ((D t e).differentiableAt (hU.mem_nhds V)).hasDerivAt.tendsto_slope.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds V)] with z j
    simp only [q,if_pos j,slope_def_field]

lemma disk_derivative_cap {f : ℂ→ℂ} {U : Set ℂ} {v : ℂ} {r M : ℝ} (hr : 0<r)
    (D : DifferentiableOn ℂ f U) (B : closedBall v r⊆U) (H : ∀ z∈U,‖f z‖≤M) :
    ‖deriv f v‖≤M/r :=
  Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr (D.diffContOnCl_ball B) (fun z e=>H z (B (sphere_subset_closedBall e)))

theorem holomorphic_interval {a b M : ℝ} {F : ℂ→ℝ→ℂ} {U : Set ℂ} (ab : a≤b) (hU : IsOpen U)
    (m : ∀ z∈U,Measurable (F z)) (D : ∀ t∈Ioc a b,DifferentiableOn ℂ (fun z=>F z t) U)
    (B : ∀ z∈U,∀ t∈Ioc a b,‖F z t‖≤M) :
    DifferentiableOn ℂ (fun z=>∫t in a..b,F z t) U := by
  intro z e
  obtain ⟨d,dp,sub⟩:=Metric.mem_nhds_iff.mp (hU.mem_nhds e)
  let r:=d/3
  have rp:0<r:=div_pos dp (by norm_num)
  have ballsub (v : ℂ) (v0 : v∈ball z r) : closedBall v r⊆U:=by
    intro y y0; apply sub
    have t:=dist_triangle y v z
    rw [mem_ball] at v0 ⊢; rw [mem_closedBall] at y0
    dsimp only [r] at v0 y0; linarith
  have dme:=spectral_derivative_measurable ab hU m D e
  have H:IntervalIntegrable (F z) volume a b:=(intervalIntegrable_iff_integrableOn_Ioc_of_le ab).mpr <|
    Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne (m z e).aestronglyMeasurable
      ((ae_restrict_mem (μ:=volume) (s:=Ioc a b) measurableSet_Ioc).mono (fun t ht=>B z e t ht))
  apply DifferentiableAt.differentiableWithinAt
  apply HasDerivAt.differentiableAt
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (s:=ball z r)
    (F':=fun v t=>deriv (fun u=>F u t) v) (bound:=fun _=>M/r) (ball_mem_nhds _ rp)
    ((show ∀ᶠ v in 𝓝 z,v∈U from hU.mem_nhds e).mono (fun v p=>(m v p).aestronglyMeasurable)) H dme ?_ intervalIntegrable_const ?_).2
  · apply ae_of_all; intro t ht v v0; rw [uIoc_of_le ab] at ht
    exact disk_derivative_cap rp (D t ht) (ballsub v v0) (fun w hw=>B w hw t ht)
  · apply ae_of_all; intro t ht v v0; rw [uIoc_of_le ab] at ht
    exact ((D t ht).differentiableAt (hU.mem_nhds (ballsub v v0 (mem_closedBall_self rp.le)))).hasDerivAt

#print axioms holomorphic_interval
end AdS4CFT3.Scalar.Thermal.Jost
