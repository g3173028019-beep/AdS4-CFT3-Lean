import AdS4CFT3.DiskQESAngularStateModePositiveAxisFlux
import AdS4CFT3.DiskQESAngularFinitePositiveModeAxisTrace

/-!
# Actual positive C¹ weak-state mode axis height
The positive finite physical radial/angular energy gives
v v′∈L¹ even when the state forcing is merely L².
The squared height consequently has a finite real axis
limit from its genuine derivative. The actual logarithmic
angular weight divergence excludes a nonzero limit; thus
the positive state response mode has actual zero axis
trace, not an assumed extra boundary condition.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_state_positive_mode_axis_height_zero {q : ℕ} (Q : 0<q) {F f g v : ℝ→ℝ}
    (V : GlobalStatePhysicalMode q F f g v)
    (R : IntegrableOn (fun t=>radialWeight t*(deriv v t)^2) (Ioo (0:ℝ) 1) volume)
    (A : IntegrableOn (fun t=>(q:ℝ)^2*angularWeight t*(v t)^2) (Ioo (0:ℝ) 1) volume):
    Tendsto v (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have I:=actual_state_modal_height_product_integrable Q V R A
  have D0:IntervalIntegrable (fun t=>2*(v t*deriv v t)) volume 0 1:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr (I.const_mul 2)
  have D:∀t∈Ioo (0:ℝ) 1,HasDerivAt (fun x=>v x^2) (2*(v t*deriv v t)) t:=by
    intro t T
    apply ((V.C1 t T).1.hasDerivAt.pow 2).congr_deriv
    ring
  obtain ⟨ℓ,L⟩:=actual_integrable_derivative_axis_limit D D0
  have M:Tendsto (fun t:ℝ=>(v (1-t))^2) (𝓝[>] (0:ℝ)) (𝓝 ℓ):=L.comp actual_reflect_axis_from_rim
  have Z:=actual_finite_positive_mode_axis_squared_zero Q M A
  rw [Z] at L
  have H:= (continuous_sqrt.continuousAt (x:=(0:ℝ))).tendsto.comp L
  rw [sqrt_zero] at H
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply H.congr
  intro t
  change sqrt (v t^2)=‖v t‖
  rw [sqrt_sq_eq_abs,Real.norm_eq_abs]

#print axioms actual_state_positive_mode_axis_height_zero
end AdS4CFT3.DiskQES.Angular
