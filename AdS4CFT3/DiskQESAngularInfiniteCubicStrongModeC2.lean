import AdS4CFT3.DiskQESAngularInfiniteCubicGlobalStrongModes
import AdS4CFT3.DiskQESAngularClassicalModeContinuity

/-!
# Every finite-energy actual corrected Fourier mode is genuinely C²
The infinite leading source has true jointly continuous
physical current derivatives on every compact strip.
Angular integration therefore gives a continuous scalar
source for every projected corrected mode. The actual
strong Jacobi equation, not a postulated elliptic
regularity axiom, gives continuity of the second radial
derivative. Classical modewise regularity now includes
the genuine zero conformal boundary trace for positive
frequencies and the measured finite energy.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace AdS4CFT3.DiskQES.Angular

theorem actual_infinite_cubic_mode_source_continuous {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) (q : ℕ) (β : ℝ):
    ContinuousOn (infiniteCubicModeSource n α j q β) (Ioo (0:ℝ) 1) := by
  intro t T
  let r:=t/2
  let s:=(t+1)/2
  let d:=(t+3)/4
  have R:0<r:=by dsimp [r];linarith only [T.1]
  have RS:r≤s:=by dsimp [r,s];linarith
  have SD:s<d:=by dsimp [s,d];linarith only [T.2]
  have D:d<1:=by dsimp [d];linarith only [T.2]
  have N:Icc r s∈𝓝 t:=Icc_mem_nhds (by dsimp [r];linarith only [T.1]) (by dsimp [s];linarith only [T.2])
  have A:ContinuousOn (cubicSourceAngularSinMoment (infiniteClosedGraph n α j) q β) (Icc r s):=
    infinite_cubic_angular_sine_moment_continuous_strip H α q β R RS SD D
  have C0:Continuous (fun x:ℝ×ℝ=>cos ((q:ℝ)*x.2+β)):=by fun_prop
  let F:=fun t φ=>infiniteCubicSourceR n α j t φ*cos ((q:ℝ)*φ+β)
  have FC:ContinuousOn (fun x:ℝ×ℝ=>F x.1 x.2) (Icc r s ×ˢ (univ:Set ℝ)):=
    (actual_infinite_cubic_source_continuous_on_strip H α R RS SD D).1.mul C0.continuousOn
  have B:ContinuousOn (fun t=>∫φ in Ioc (0:ℝ) (2*π),F t φ) (Icc r s):=
    compact_periodic_integral_parameter_continuous (F:=F) FC
  have X:ContinuousOn (infiniteCubicModeSource n α j q β) (Icc r s):=
    (A.const_mul (q:ℝ)).add B
  exact (X.continuousAt N).continuousWithinAt

theorem actual_infinite_cubic_mode_C2 {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (H : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α)
    (q : ℕ) (β : ℝ):
    let H0:=infinite_closed_graph_physical H.smooth α O
    let P:=infinite_closed_graph_circle_periodic n α j
    let B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
      (uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior)
    let u:=periodicCubicWeakCorrection H0 P B (fun x X=>actual_infinite_quad_uniform_bound H α X)
    let U:u∈periodicPhysicalClosure H0 P:=(periodicPhysicalClosure H0 P).starProjection_apply_mem _
    let z:=physicalClosureHeight H0 (periodic_gradient_closure_le H0 P U)
    ∃v:ℝ→ℝ,ContDiffOn ℝ 2 v (Ioo (0:ℝ) 1) ∧
      MixedModeResponse q (infiniteCubicModeSource n α j q β) v ∧
      v=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] weakPointwiseCosMoment z q β ∧
      deriv v=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] weakPointwiseCosMoment (weakUnweightedR u) q β ∧
      IntegrableOn (fun t=>radialWeight t*(deriv v t)^2) (Ioo (0:ℝ) 1) volume ∧
      IntegrableOn (fun t=>(q:ℝ)^2*angularWeight t*(v t)^2) (Ioo (0:ℝ) 1) volume ∧
      (0<q→Tendsto v (𝓝[>] (0:ℝ)) (𝓝 0)) := by
  dsimp only
  obtain ⟨v,V,E,D,R,A,L⟩:=actual_infinite_cubic_global_strong_mode H α O q β
  exact ⟨v,classical_sourced_mode_contDiffOn_two V (actual_infinite_cubic_mode_source_continuous H.smooth α q β),
    V,E,D,R,A,L⟩

#print axioms actual_infinite_cubic_mode_C2
end AdS4CFT3.DiskQES.Angular
