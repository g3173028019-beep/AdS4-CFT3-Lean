import AdS4CFT3.DiskQESCovariantRadialJacobiGlobalModeEnergy
import AdS4CFT3.DiskQESAngularStateModeAxisHeightTrace

/-! # True positive-frequency axis height trace for coupled modes

The actual global C¹ physical normal mode has finite
weighted gradient energy. For positive angular frequency
the physical radial/angular product estimate controls
height times derivative in L¹. Hence the squared height
has a genuine finite axis limit; the angular weight's
logarithmic divergence forces that limit to vanish.
No scalar decoupled equation or assumed C² regularity
is needed for either of the coupled normal components.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem global_measured_C1_mode_height_product_integrable {q:ℕ} (Q:0<q) {f g v:ℝ→ℝ}
    (V:GlobalMeasuredC1Mode f g v)
    (R:IntegrableOn (fun t=>radialWeight t*(deriv v t)^2) (Ioo (0:ℝ) 1) volume)
    (A:IntegrableOn (fun t=>(q:ℝ)^2*angularWeight t*(v t)^2) (Ioo (0:ℝ) 1) volume):
    IntegrableOn (fun t=>v t*deriv v t) (Ioo (0:ℝ) 1) volume:=by
  have VC:ContinuousOn v (Ioo (0:ℝ) 1):=fun t T=>(V.C1 t T).1.continuousAt.continuousWithinAt
  have DC:ContinuousOn (deriv v) (Ioo (0:ℝ) 1):=fun t T=>(V.C1 t T).2.continuousWithinAt
  have I:IntegrableOn (fun t=>(radialWeight t*(deriv v t)^2+(q:ℝ)^2*angularWeight t*(v t)^2)/(2*(q:ℝ)))
      (Ioo (0:ℝ) 1) volume:=(R.add A).div_const _
  apply I.mono' ((VC.mul DC).aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
  change ‖v t*deriv v t‖≤_
  rw [Real.norm_eq_abs,mul_comm (v t)]
  exact (le_div_iff₀ (by positivity : 0<2*(q:ℝ))).mpr
    ((mul_comm _ _).trans_le (positive_mode_physical_product_bound Q (deriv v t) (v t) T))

theorem global_measured_C1_mode_positive_axis_zero {q:ℕ} (Q:0<q) {f g v:ℝ→ℝ}
    (V:GlobalMeasuredC1Mode f g v)
    (R:IntegrableOn (fun t=>radialWeight t*(deriv v t)^2) (Ioo (0:ℝ) 1) volume)
    (A:IntegrableOn (fun t=>(q:ℝ)^2*angularWeight t*(v t)^2) (Ioo (0:ℝ) 1) volume):
    Tendsto v (𝓝[<] (1:ℝ)) (𝓝 0):=by
  have I:=global_measured_C1_mode_height_product_integrable Q V R A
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
  have H:=(continuous_sqrt.continuousAt (x:=(0:ℝ))).tendsto.comp L
  rw [sqrt_zero] at H
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply H.congr
  intro t
  change sqrt (v t^2)=‖v t‖
  rw [sqrt_sq_eq_abs,Real.norm_eq_abs]

theorem SmallActualCovariantRadialSolution.global_actual_state_jacobi_positive_mode_axis {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (F J:DiskGradientL2) (i:Fin 2) (q:ℕ) (β:ℝ) (Q:0<q):
    let u:=S.stateJacobiResponse F J
    ∃v:ℝ→ℝ,GlobalMeasuredC1Mode (S.jacobiHeightMoment u i q β) (S.jacobiHeightRadialMoment u i q β) v ∧
      IntegrableOn (fun t=>radialWeight t*(deriv v t)^2) (Ioo (0:ℝ) 1) volume ∧
      IntegrableOn (fun t=>(q:ℝ)^2*angularWeight t*(v t)^2) (Ioo (0:ℝ) 1) volume ∧
      Tendsto v (𝓝[>] (0:ℝ)) (𝓝 0) ∧ Tendsto v (𝓝[<] (1:ℝ)) (𝓝 0):=by
  obtain ⟨v,V,R,A,_,_,L⟩:=S.global_actual_state_jacobi_mode_energy F J i q β
  exact ⟨v,V,R,A,L,global_measured_C1_mode_positive_axis_zero Q V R A⟩

#print axioms SmallActualCovariantRadialSolution.global_actual_state_jacobi_positive_mode_axis
end AdS4CFT3.DiskQES.Covariant
