import AdS4CFT3.DiskQESAngularZeroModeShiftedFluxRigidity
import AdS4CFT3.DiskQESAngularPositiveModeParsevalDensity
import AdS4CFT3.DiskQESAngularInfiniteCubicZeroModeEnergy
import AdS4CFT3.DiskQESAngularInfiniteCubicModeFullEnergy

/-!
# Exact measured zero Fourier energy equals the genuine regular mean graph

The already verified zero-frequency height moment has a
strong radial representative. Its shifted current is
constant by the true q=0 equation; dual finite source
energy and physical axis degeneracy force that constant
zero. Its actual derivative is exactly 2π times the
actual circular mean slope. The sine zero-channel and
the angular zero-channel vanish. Therefore the zero
entry of the full physical Parseval decomposition equals
the exact quadratic energy of the genuine regular radial
mean graph, not an artificially constrained positive
mode or an independent formal zero coefficient.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem actual_mean_graph_quad_exact {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (H : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ):
    graphQuadValue (actualCubicMeanGraph (infiniteClosedGraph n α j))=
      π*(∫t in Ioo (0:ℝ) 1,radialWeight t*(actualCubicMeanSlope (infiniteClosedGraph n α j) t)^2) := by
  let h:=infiniteClosedGraph n α j
  let g:=actualCubicMeanGraph h
  let μ:=volume.restrict (Ioo (0:ℝ) 1)
  let ν:=volume.restrict (Ioc (0:ℝ) (2*π))
  have G:PhysicalFiniteGraph g:=actual_cubic_mean_graph_physical H α
  have I:Integrable (fullQuad (measuredGraphR g) (measuredGraphA g)) (μ.prod ν):=G.finiteQuad
  unfold graphQuadValue
  change (∫x,fullQuad (measuredGraphR g) (measuredGraphA g) x ∂μ.prod ν)=_
  rw [integral_prod _ I,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
  have J:(∫φ,fullQuad (measuredGraphR g) (measuredGraphA g) (t,φ) ∂ν)=
      ∫φ,(radialWeight t*(actualCubicMeanSlope h t)^2)/2 ∂ν := by
    apply integral_congr_ae
    exact ae_of_all _ fun φ=>by
      unfold fullQuad quadratic measuredGraphR measuredGraphA
      change (radialWeight t*(graphRadial g t φ)^2+angularWeight t*(graphAngular g t φ)^2)/2=_
      rw [actual_cubic_mean_graph_radial H α T φ,actual_cubic_mean_graph_angular h t φ]
      ring
  rw [J,integral_const,smul_eq_mul]
  have E:ν.real univ=2*π:=by unfold ν;simp [Measure.real,Real.volume_Ioc,pi_pos.le]
  rw [E]
  ring

theorem actual_cubic_zero_source_mean_current (h : ℝ→ℝ→ℝ) (t : ℝ):
    cubicSourceRadialCosMoment h 0 0 t=(2*π)*actualCubicMeanCurrent h t := by
  unfold cubicSourceRadialCosMoment weakPointwiseCosMoment actualCubicMeanCurrent physicalCubicRadialCurrent
  rw [intervalIntegral.integral_of_le (by positivity)]
  simp only [Nat.cast_zero,zero_mul,zero_add,cos_zero,mul_one]
  have P:0<2*π:=by positivity
  field_simp [P.ne'] <;>ring

theorem actual_periodic_zero_mode_signed_energy {h₀ : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h₀) (P : CirclePeriodicGraph h₀) {u : DiskEnergyHilbert}
    (U : u∈periodicPhysicalClosure H P) {v : ℝ→ℝ}
    (V : v=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] weakPointwiseCosMoment
      (physicalClosureHeight H (periodic_gradient_closure_le H P U)) 0 0)
    (D : deriv v=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] weakPointwiseCosMoment (weakUnweightedR u) 0 0):
    physicalSignedWeakModeEnergy u 0=(1/(4*π))*(∫t in Ioo (0:ℝ) 1,radialWeight t*(deriv v t)^2) := by
  let z:=physicalClosureHeight H (periodic_gradient_closure_le H P U)
  have W:(fun _:ℝ=>0)=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] weakPointwiseCosMoment z 0 (0-π/2):=by
    exact ae_of_all _ fun t=>by
      unfold weakPointwiseCosMoment
      simp
  have WD:deriv (fun _:ℝ=>0)=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] weakPointwiseCosMoment (weakUnweightedR u) 0 (0-π/2):=by
    exact ae_of_all _ fun t=>by
      unfold weakPointwiseCosMoment
      simp
  have E:=actual_classical_mode_pair_signed_energy H P U 0 V W D WD
  norm_num [physicalClassicalModeDensity] at E
  calc
    _=_:=E
    _=_:=by field_simp [pi_ne_zero] <;>ring

theorem actual_infinite_cubic_zero_mode_parseval_energy {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ}
    {a b c C : ℝ} {M : ℕ→ℝ} (H : CommonSupportFourierData n j a b c C M)
    (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α):
    let h:=infiniteClosedGraph n α j
    let H0:=infinite_closed_graph_physical H.smooth α O
    let P:=infinite_closed_graph_circle_periodic n α j
    let B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
      (uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior)
    let u:=periodicCubicWeakCorrection H0 P B (fun x X=>actual_infinite_quad_uniform_bound H α X)
    physicalSignedWeakModeEnergy u 0=graphQuadValue (actualCubicMeanGraph h) := by
  dsimp only
  let h:=infiniteClosedGraph n α j
  have H0:=infinite_closed_graph_physical H.smooth α O
  have P:=infinite_closed_graph_circle_periodic n α j
  have B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
    (uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior)
  let u:=periodicCubicWeakCorrection H0 P B (fun x X=>actual_infinite_quad_uniform_bound H α X)
  have U:u∈periodicPhysicalClosure H0 P:=(periodicPhysicalClosure H0 P).starProjection_apply_mem _
  obtain ⟨v,V,Vm,Vd,R,W,L⟩:=actual_infinite_cubic_global_strong_mode H α O 0 0
  have D:∀t∈Ioo (0:ℝ) 1,HasDerivAt (fun x=>radialWeight x*deriv v x-cubicSourceRadialCosMoment h 0 0 x) 0 t:=by
    intro t T
    have E:=actual_infinite_cubic_mode_shifted_equation H.smooth α 0 0 V T
    norm_num at E
    exact E
  have S:MemLp (fun t=>cubicSourceRadialCosMoment h 0 0 t/sqrt (radialWeight t)) 2
      (volume.restrict (Ioo (0:ℝ) 1)):=
    (actual_cubic_source_mode_normalized_memLp H0 B (fun x X=>actual_infinite_quad_uniform_bound H α X) 0 0).1
  have E:=actual_zero_mode_shifted_flux_rigid V.jets D R S
  have VS:∀t∈Ioo (0:ℝ) 1,deriv v t=(2*π)*actualCubicMeanSlope h t:=by
    intro t T
    have P:0<radialWeight t:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
    have H:=E t T
    rw [actual_cubic_zero_source_mean_current] at H
    unfold actualCubicMeanSlope
    rw [←mul_div_assoc]
    apply (eq_div_iff P.ne').mpr
    rwa [mul_comm] 
  change physicalSignedWeakModeEnergy u 0=graphQuadValue (actualCubicMeanGraph h)
  rw [actual_periodic_zero_mode_signed_energy H0 P U Vm Vd,actual_mean_graph_quad_exact H α]
  have X:(∫t in Ioo (0:ℝ) 1,radialWeight t*(deriv v t)^2)=
      (2*π)^2*(∫t in Ioo (0:ℝ) 1,radialWeight t*(actualCubicMeanSlope h t)^2):=by
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
    rw [VS t T];ring
  rw [X]
  field_simp [pi_ne_zero] <;>ring

#print axioms actual_infinite_cubic_zero_mode_parseval_energy
end AdS4CFT3.DiskQES.Angular
