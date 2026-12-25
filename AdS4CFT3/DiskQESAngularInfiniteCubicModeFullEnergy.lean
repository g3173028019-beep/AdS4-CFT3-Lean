import AdS4CFT3.DiskQESAngularInfiniteCubicModeCompleteEndpoints
import AdS4CFT3.DiskQESAngularCubicSourceModeWeightedWork
import AdS4CFT3.DiskQESAngularCubicRadialModeAxisCurrent
import AdS4CFT3.DiskQESAngularPositiveModeAxisEnergyFlux

/-!
# Actual full physical on-shell modal energy balance
Each actual positive-frequency output mode of the complete
periodic cubic weak correction now has real C² interior
regularity, finite physical energy, the true normalizable
UV coefficient, and zero actual axis trace. Its source
moments have actual dual weighted L² energy, so both source
works are integrable. The exact shifted energy flux
vanishes at both physical endpoints (the axis uses its
linearly degenerate p and actual integrable u u′).
Taking the actual full interval FTC yields
  ∫₀¹ [p u′²+q² w u²] dt=∫₀¹[A u′−q B u] dt.
This is the true physical projected energy balance, not
merely an equality on formal finite harmonic coefficients.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_infinite_cubic_mode_shifted_equation
    {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) (q : ℕ) (β : ℝ)
    {v : ℝ→ℝ} (V : MixedModeResponse q (infiniteCubicModeSource n α j q β) v)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    HasDerivAt (fun x=>radialWeight x*deriv v x-cubicSourceRadialCosMoment (infiniteClosedGraph n α j) q β x)
      ((q:ℝ)^2*angularWeight t*v t+(q:ℝ)*cubicSourceAngularSinMoment (infiniteClosedGraph n α j) q β t) t := by
  have E:=actual_infinite_cubic_radial_cos_moment_derivative H α q β T
  apply ((V.equation t T).fun_sub E).congr_deriv
  unfold infiniteCubicModeSource
  ring

theorem actual_infinite_cubic_positive_mode_full_energy {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ}
    {a b c C : ℝ} {M : ℕ→ℝ} (H : CommonSupportFourierData n j a b c C M)
    (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α) (q : ℕ) (Q : 0<q) (β : ℝ):
    let h:=infiniteClosedGraph n α j
    let A:=cubicSourceRadialCosMoment h q β
    let B:=cubicSourceAngularSinMoment h q β
    let H0:=infinite_closed_graph_physical H.smooth α O
    let P:=infinite_closed_graph_circle_periodic n α j
    let B0:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
      (uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior)
    let u:=periodicCubicWeakCorrection H0 P B0 (fun x X=>actual_infinite_quad_uniform_bound H α X)
    let U:u∈periodicPhysicalClosure H0 P:=(periodicPhysicalClosure H0 P).starProjection_apply_mem _
    let z:=physicalClosureHeight H0 (periodic_gradient_closure_le H0 P U)
    ∃(v:ℝ→ℝ) (ℓ:ℝ),ContDiffOn ℝ 2 v (Ioo (0:ℝ) 1) ∧
      MixedModeResponse q (infiniteCubicModeSource n α j q β) v ∧
      v=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] weakPointwiseCosMoment z q β ∧
      deriv v=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] weakPointwiseCosMoment (weakUnweightedR u) q β ∧
      IntegrableOn (fun t=>radialWeight t*(deriv v t)^2) (Ioo (0:ℝ) 1) volume ∧
      IntegrableOn (fun t=>(q:ℝ)^2*angularWeight t*(v t)^2) (Ioo (0:ℝ) 1) volume ∧
      Tendsto (fun t=>v t/t^3) (𝓝[>] (0:ℝ)) (𝓝 (ℓ/3)) ∧
      Tendsto v (𝓝[<] (1:ℝ)) (𝓝 0) ∧
      (∫t in Ioo (0:ℝ) 1,radialWeight t*(deriv v t)^2+(q:ℝ)^2*angularWeight t*(v t)^2)=
        ∫t in Ioo (0:ℝ) 1,A t*deriv v t-(q:ℝ)*B t*v t := by
  dsimp only
  let h:=infiniteClosedGraph n α j
  let A:=cubicSourceRadialCosMoment h q β
  let B:=cubicSourceAngularSinMoment h q β
  obtain ⟨v,ℓ,VC,V,Vm,Vd,R,W,L0,F,D,N,L1⟩:=actual_infinite_cubic_positive_mode_complete_endpoints H α O q Q β
  have B0:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
    (uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior)
  have E:∀t∈Ioo (0:ℝ) 1,HasDerivAt (fun x=>radialWeight x*deriv v x-A x)
      ((q:ℝ)^2*angularWeight t*v t+(q:ℝ)*B t) t:=fun t T=>
    actual_infinite_cubic_mode_shifted_equation H.smooth α q β V T
  obtain ⟨S,T⟩:=actual_cubic_source_full_modal_work_integrable (infinite_closed_graph_physical H.smooth α O)
    B0 (fun x X=>actual_infinite_quad_uniform_bound H α X) q β V.jets R W
  have Aax:Tendsto A (𝓝[<] (1:ℝ)) (𝓝 0):=actual_cubic_radial_source_axis_zero B0
    (fun x X=>actual_infinite_quad_uniform_bound H α X) q β
  have Au:Tendsto A (𝓝[>] (0:ℝ)) (𝓝 0):=(actual_infinite_cubic_source_moment_rim_limits H α q β).1
  have U0:Tendsto (physicalModalEnergyFlux v A) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have G:=L0.mul (F.sub Au)
    rw [sub_zero,zero_mul] at G
    exact G
  have U1:=actual_positive_mode_axis_energy_flux_zero Q V.jets E R W S T Aax
  exact ⟨v,ℓ,VC,V,Vm,Vd,R,W,N,L1,actual_modal_full_energy_balance V.jets E R W S T U0 U1⟩

#print axioms actual_infinite_cubic_positive_mode_full_energy
end AdS4CFT3.DiskQES.Angular
