import AdS4CFT3.DiskQESAngularInfiniteCubicMeanPhysicalGraph
import AdS4CFT3.DiskQESAngularPeriodicWeakCubicPhysicalPDE

/-!
# Actual regular zero-mode response tested against every radial physical graph

For an infinite real mixed cubic source, its genuine
axisymmetric primitive solves the exact physical radial
Jacobi weak equation: Fubini of actual finite-energy work
reduces the nonlinear source to the actual mean current.
Consequently its physical gradient is the radial component
of the unique completed periodic weak correction, in the
sense of identical pairings against all actual radial
physical trials. It is a genuinely regular radial solution,
not a postulated constant Fourier coefficient.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

def radialPhysicalTrialGraph (f : ℝ→ℝ) (t _φ : ℝ) := f t

theorem radial_physical_trial_periodic (f : ℝ→ℝ):CirclePeriodicGraph (radialPhysicalTrialGraph f):=fun _ _=>rfl

theorem actual_cubic_mean_radial_weak {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (H : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α)
    {f : ℝ→ℝ} (G : PhysicalFiniteGraph (radialPhysicalTrialGraph f)):
    graphCrossValue (actualCubicMeanGraph (infiniteClosedGraph n α j)) (radialPhysicalTrialGraph f)=
      cubicGraphWeakWork (infiniteClosedGraph n α j) (radialPhysicalTrialGraph f) := by
  let h:=infiniteClosedGraph n α j
  let g0:=actualCubicMeanGraph h
  let g:=radialPhysicalTrialGraph f
  have H0:=infinite_closed_graph_physical H.smooth α O
  have G0:=actual_cubic_mean_graph_physical H α
  have B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
    (uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior)
  have I:=full_cross_integrable G0.measuredR G0.measuredA G.measuredR G.measuredA G0.finiteQuad G.finiteQuad
  have J:=cubic_weak_work_integrable H0 G B (fun x X=>actual_infinite_quad_uniform_bound H α X)
  unfold graphCrossValue cubicGraphWeakWork
  unfold diskMeasure at I J ⊢
  rw [integral_prod _ I,integral_prod _ J]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t T
  have P:0<radialWeight t:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
  have A:(fun φ=>fullCross (measuredGraphR g0) (measuredGraphA g0) (measuredGraphR g) (measuredGraphA g) (t,φ))=
      fun _=>radialWeight t*actualCubicMeanSlope h t*deriv f t:=by
    funext φ
    unfold fullCross crossDensity measuredGraphR measuredGraphA g0 g
    rw [actual_cubic_mean_graph_radial H α T,actual_cubic_mean_graph_angular]
    have R:graphRadial (radialPhysicalTrialGraph f) t φ=deriv f t:=rfl
    simp only [Prod.fst,Prod.snd,R,mul_zero,zero_mul,add_zero]
    rfl
  have V:(fun φ=>cubicGraphWeakDensity h g (t,φ))=fun φ=>
      (cubicWeakMultiplier h (t,φ)*linearRadial h t φ)*deriv f t:=by
    funext φ
    unfold cubicGraphWeakDensity cubicWeakMultiplier fullCross crossDensity linearRadial measuredGraphR measuredGraphA g
    have D:graphAngular (radialPhysicalTrialGraph f) t φ=0:=deriv_const _ _
    have R:graphRadial (radialPhysicalTrialGraph f) t φ=deriv f t:=rfl
    rw [D,R,mul_zero,add_zero]
    ring
  change (∫φ in Ioc (0:ℝ) (2*π),fullCross (measuredGraphR g0) (measuredGraphA g0) (measuredGraphR g) (measuredGraphA g) (t,φ))=
    ∫φ in Ioc (0:ℝ) (2*π),cubicGraphWeakDensity h g (t,φ)
  rw [A,V,integral_const,integral_mul_const]
  have E:(volume.restrict (Ioc (0:ℝ) (2*π))).real univ=2*π:=by
    simp [Measure.real,Real.volume_Ioc,pi_pos.le]
  rw [E]
  rw [smul_eq_mul]
  unfold actualCubicMeanSlope actualCubicMeanCurrent
  rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*π)]
  field_simp [P.ne',two_pi_pos.ne'] <;>ring

theorem periodic_cubic_zero_mode_pairing {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (H : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α)
    {f : ℝ→ℝ} (G : PhysicalFiniteGraph (radialPhysicalTrialGraph f)):
    let H0:=infinite_closed_graph_physical H.smooth α O
    let P:=infinite_closed_graph_circle_periodic n α j
    let B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
      (uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior)
    let u:=periodicCubicWeakCorrection H0 P B (fun x X=>actual_infinite_quad_uniform_bound H α X)
    inner ℝ u (diskEnergyVector G)=inner ℝ (diskEnergyVector (actual_cubic_mean_graph_physical H α)) (diskEnergyVector G) := by
  dsimp only
  have H0:=infinite_closed_graph_physical H.smooth α O
  have P:=infinite_closed_graph_circle_periodic n α j
  have B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
    (uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior)
  rw [periodic_cubic_weak_equation_on_closure H0 P B (fun x X=>actual_infinite_quad_uniform_bound H α X)
    (periodic_gradient_mem H0 P G (radial_physical_trial_periodic f)),cubic_energy_source_pair_exact H0 G B
    (fun x X=>actual_infinite_quad_uniform_bound H α X),disk_energy_inner_exact]
  exact (actual_cubic_mean_radial_weak H α O G).symm

#print axioms actual_cubic_mean_radial_weak
#print axioms periodic_cubic_zero_mode_pairing
end AdS4CFT3.DiskQES.Angular
