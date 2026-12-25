import AdS4CFT3.DiskQESAngularGlobalStateModalACResponse
import AdS4CFT3.DiskQESAngularInfiniteCubicGlobalStrongModes
import AdS4CFT3.DiskQESAngularWeakModeRimAnchor

/-!
# Actual global measured state force mode: C¹, weak flux and full physical energy
For any true L² state height force, all actual nonnegative
frequency measured moments have actual global C¹ radial
representatives. The actual flux satisfies its compact
integral equation, the true full weighted radial and
angular energies are finite, and the UV zero trace is
inherited from the actual completed physical graph space
even at q=0. This is an actual regularity/energy result
for the state Riesz response, without a classical C²
hypothesis on the state entropy kernel.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_state_force_global_measured_mode {h₀ : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h₀) (P : CirclePeriodicGraph h₀) (F : DiskGradientL2) (q : ℕ) (β : ℝ):
    let u:=periodicHeightForce H P F
    let z:=periodicHeightOperator H P u
    ∃v:ℝ→ℝ,GlobalStatePhysicalMode q (weakPointwiseCosMoment F q β)
      (weakPointwiseCosMoment z q β) (weakPointwiseCosMoment (weakUnweightedR u.1) q β) v ∧
      IntegrableOn (fun t=>radialWeight t*(deriv v t)^2) (Ioo (0:ℝ) 1) volume ∧
      IntegrableOn (fun t=>(q:ℝ)^2*angularWeight t*(v t)^2) (Ioo (0:ℝ) 1) volume ∧
      IntegrableOn (fun t=>(v t)^2) (Ioo (0:ℝ) 1) volume ∧
      Tendsto v (𝓝[>] (0:ℝ)) (𝓝 0) := by
  dsimp only
  let u:=periodicHeightForce H P F
  let z:=periodicHeightOperator H P u
  let f:=weakPointwiseCosMoment z q β
  let g:=weakPointwiseCosMoment (weakUnweightedR u.1) q β
  let J:=weakPointwiseCosMoment F q β
  have L:∀k:ℕ,∃v:ℝ→ℝ,LocalStatePhysicalMode q J f g (physicalModalWindowLower k) (physicalModalWindowUpper k) v:=by
    intro k
    obtain ⟨R,RS,S⟩:=physical_modal_window_contract k
    exact actual_state_force_local_AC_mode H P F q β R RS S
  have I:=actual_global_cos_moment_integrable (Lp.memLp F) q β
  have FI:∀r s,0 < r → r ≤ s → s < 1 →IntervalIntegrable J volume r s:=by
    intro r s R RS S
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le RS).mpr
    exact I.mono_set (fun t T=>⟨R.trans T.1,T.2.trans_lt S⟩)
  obtain ⟨v,V⟩:=actual_global_state_mode_glue q J f g L FI
  obtain ⟨R,A⟩:=actual_classical_representative_mode_energy H P u.2 q β V.measured V.derivative
  have H2:IntegrableOn (fun t=>(v t)^2) (Ioo (0:ℝ) 1) volume:=by
    apply (actual_cos_mode_L2 (Lp.memLp z) q β).congr
    filter_upwards [V.measured] with t T
    rw [T]
  have VC:ContinuousOn v (Ioo (0:ℝ) 1):=fun t T=>(V.C1 t T).1.continuousAt.continuousWithinAt
  have Z:=continuous_measured_mode_rim_bound H (periodic_gradient_closure_le H P u.2) q β VC V.measured
  exact ⟨v,V,R,A,H2,Z.2⟩

#print axioms actual_state_force_global_measured_mode
end AdS4CFT3.DiskQES.Angular
