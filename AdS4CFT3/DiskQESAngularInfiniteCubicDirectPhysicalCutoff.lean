import AdS4CFT3.DiskQESAngularCubicSourceAngularRegularEnergy
import AdS4CFT3.DiskQESAngularInfiniteCubicActualSpectralReconstruction
import AdS4CFT3.DiskQESAngularUniformHeightL2Identification
import AdS4CFT3.DiskQESAngularDirectWeakPhysicalCutoff

/-!
# Direct physical-z finite area of the actual angular-regular weak cubic QES
For the explicit physical angular Sobolev input on the
actual weighted cubic currents, all of the true positive
classical measured mode height envelopes are summable.
Their full uniform Fourier height including the regular
zero mode is the actual completed weak L² height, with
a true uniform t^(3/2) UV trace. This trace suffices for
the direct physical-z regulator of the actual graph
with its genuine measured weak gradients. Its finite
part is −2π plus the exact non-polynomial complete weak
area. Unlike the ordered truncation limit, no mode cutoff
is necessary for the measured full height in this theorem.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_infinite_cubic_direct_physical_cutoff {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ}
    {a b c C : ℝ} {M : ℕ→ℝ} (H : CommonSupportFourierData n j a b c C M)
    (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α) (S : PhysicalCubicSourceAngularRegularity (infiniteClosedGraph n α j)):
    let h:=infiniteClosedGraph n α j
    let H0:=infinite_closed_graph_physical H.smooth α O
    let P:=infinite_closed_graph_circle_periodic n α j
    let B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
      (uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior)
    let u:=periodicCubicWeakCorrection H0 P B (fun x X=>actual_infinite_quad_uniform_bound H α X)
    let U:u∈periodicPhysicalClosure H0 P:=(periodicPhysicalClosure H0 P).starProjection_apply_mem _
    let z:=physicalClosureHeight H0 (periodic_gradient_closure_le H0 P U)
    ∃(cs sn:ℕ+→ℝ→ℝ) (D:ℝ),
      let f:=actualFullUniformFourierHeight (actualCubicMeanGraph h) cs sn
      Measurable f ∧ f=ᵐ[diskMeasure] z ∧ 0≤D ∧
      (∀t∈Icc (0:ℝ) 1,∀φ,|f (t,φ)|≤D*t*sqrt t) ∧
      Tendsto (fun p:ℝ=>fullPhysicalArea p f (weakUnweightedR u) (weakUnweightedA u)-2*π/p)
        (𝓝[>] (0:ℝ)) (𝓝 (-2*π+weakPhysicalAreaDefect u)) := by
  dsimp only
  let h:=infiniteClosedGraph n α j
  have H0:=infinite_closed_graph_physical H.smooth α O
  have P:=infinite_closed_graph_circle_periodic n α j
  have B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
    (uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior)
  let u:=periodicCubicWeakCorrection H0 P B (fun x X=>actual_infinite_quad_uniform_bound H α X)
  have U:u∈periodicPhysicalClosure H0 P:=(periodicPhysicalClosure H0 P).starProjection_apply_mem _
  obtain ⟨cs,sn,R,HC,HS,RP,L⟩:=actual_infinite_cubic_spectral_reconstruction H α O
  have Q:=actual_cubic_output_pair_weighted_summable H α O S cs sn HC HS
  have E:=actual_phase_pair_envelope_summable cs sn (fun q=>(HC q).physical) (fun q=>(HS q).physical) Q
  let f:=actualFullUniformFourierHeight (actualCubicMeanGraph h) cs sn
  have G0:=actual_cubic_mean_graph_physical H α
  have MF:Measurable f:=actual_full_uniform_fourier_height_measurable G0 (fun q=>(HC q).physical) (fun q=>(HS q).physical) E
  obtain ⟨D,D0,TB⟩:=actual_full_fourier_height_three_halves G0 (fun q=>(HC q).physical) (fun q=>(HS q).physical) E
  have Z:MemLp f 2 diskMeasure:=actual_uniform_height_chart_memLp MF TB
  have UF:=actual_full_fourier_height_uniform_limit (g:=actualCubicMeanGraph h) (fun q=>(HC q).physical) (fun q=>(HS q).physical) E
  have ID:f=ᵐ[diskMeasure] (physicalClosureHeight H0 (periodic_gradient_closure_le H0 P U):DiskGradientL2):=
    actual_periodic_uniform_height_identification H0 P R RP U L Z UF
  exact ⟨cs,sn,D,MF,ID,D0,TB,direct_weak_measured_physical_finite_part MF u D0 TB⟩

#print axioms actual_infinite_cubic_direct_physical_cutoff
end AdS4CFT3.DiskQES.Angular
