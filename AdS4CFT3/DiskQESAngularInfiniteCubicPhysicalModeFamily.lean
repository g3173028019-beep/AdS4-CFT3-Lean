import AdS4CFT3.DiskQESAngularPositiveModePhysicalExtension
import AdS4CFT3.DiskQESAngularInfiniteCubicModeGreenCoefficient
import AdS4CFT3.DiskQESAngularInfiniteCubicCompleteSpectralEnergy

/-!
# Actual globally physical Fourier modes of the infinite cubic correction
Every measured positive output channel has a genuine
closed physical response, including the exceptional
dipole. The exact source-probe Green readout determines
its actual UV normalizable coefficient; the class of
extensions is continuous with zero physical endpoint
height, genuine bounded cubic UV height and actual finite
physical gradient energy. The extension agrees a.e. with
both measured weak moments, not only with an ODE.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

structure PhysicalMeasuredClosedMode (q : ℕ) (F : ℝ→ℝ) (z : ℝ×ℝ→ℝ)
    (u : DiskEnergyHilbert) (β : ℝ) (v : ℝ→ℝ) : Prop where
  physical : MixedPhysicalModeResponse q F v
  measuredHeight : v=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] weakPointwiseCosMoment z q β
  measuredSlope : deriv v=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] weakPointwiseCosMoment (weakUnweightedR u) q β

theorem actual_infinite_cubic_closed_measured_mode {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ}
    {a b c C : ℝ} {M : ℕ→ℝ} (H : CommonSupportFourierData n j a b c C M)
    (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α) (q : ℕ) (Q : 0<q) (β : ℝ):
    let h:=infiniteClosedGraph n α j
    let H0:=infinite_closed_graph_physical H.smooth α O
    let P:=infinite_closed_graph_circle_periodic n α j
    let B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
      (uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior)
    let u:=periodicCubicWeakCorrection H0 P B (fun x X=>actual_infinite_quad_uniform_bound H α X)
    let U:u∈periodicPhysicalClosure H0 P:=(periodicPhysicalClosure H0 P).starProjection_apply_mem _
    let z:=physicalClosureHeight H0 (periodic_gradient_closure_le H0 P U)
    ∃v:ℝ→ℝ,PhysicalMeasuredClosedMode q (infiniteCubicModeSource n α j q β) z u β v ∧
      v 0=0 ∧ v 1=0 ∧ Continuous v ∧
      Tendsto (fun t=>v t/t^3) (𝓝[>] (0:ℝ)) (𝓝 (physicalCubicModeBoundaryFlux h q β/3)) := by
  dsimp only
  obtain ⟨v,VC,V,Vm,Vd,R,A,L0,L1,J,D,N⟩:=actual_infinite_cubic_positive_mode_green_coefficient H α O q Q β
  let e:=closedPositiveMode v
  have E:=actual_positive_mode_physical_extension V L0 L1 N R A
  have E0:e=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] v:=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
    exact closed_positive_mode_eq T
  have E1:deriv e=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] deriv v:=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
    exact closed_positive_mode_deriv T
  refine ⟨e,⟨E,E0.trans Vm,E1.trans Vd⟩,by simp [e,closedPositiveMode],by simp [e,closedPositiveMode],
    closed_positive_mode_continuous V.jets L0 L1,?_⟩
  apply N.congr'
  have T:Ioo (0:ℝ) 1∈𝓝[>] (0:ℝ):=Ioo_mem_nhdsGT (by norm_num)
  filter_upwards [T] with t T
  change v t / t^3 = closedPositiveMode v t / t^3
  rw [closed_positive_mode_eq T]

#print axioms actual_infinite_cubic_closed_measured_mode
end AdS4CFT3.DiskQES.Angular
