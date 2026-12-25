import AdS4CFT3.ThermalHairHomogeneousActualStaticForcedCompleteness
import AdS4CFT3.ThermalHairHomogeneousStaticConjugateTip

/-!
# Genuine independent static scalar solutions for real controls are real

The static Jacobi coefficients and true thermal forcing
are real when the independent charge is real. The
complex-conjugate field solves precisely the same
differential equation and retains the same regular
horizon data and finite derivative trace. Completeness
and uniqueness then imply the entire physical forced
scalar is real, not just its projective BF response.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex ComplexConjugate
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem ActualHomogeneousJostData.actual_static_forced_conjugate
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ) (B:WeylBackground P)
    {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    {a J:ℂ} {v:ℝ→ℂ} (H:ActualStaticForcedSolution P a J v):
    ActualStaticForcedSolution P (conj a) (conj J) (fun r=>conj (v r)):=by
  have F:=actual_static_forced_differential_conjugate (actual_static_forced_differential_readout B H.field H.master)
  have D:=static_conjugate_derivative_tip H.field (A.actual_static_forced_regular_derivative_trace T H)
  exact A.actual_static_regular_forced_field_complete B T (a:=conj a) (J:=conj J) (v:=fun r=>conj (v r))
    (Complex.continuous_conj.comp H.volterra.continuous) (congrArg conj H.volterra.horizon)
    F.field (actual_static_forced_master_readout B (conj J) F) D

theorem ActualHomogeneousJostData.actual_static_forced_real
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ) (B:WeylBackground P)
    {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    {a J:ℂ} {v:ℝ→ℂ} (H:ActualStaticForcedSolution P a J v) (ar:a.im=0) (Jr:J.im=0):
    ∀r≥P.R,(v r).im=0:=by
  have Q:=A.actual_static_forced_conjugate B T H
  rw [Complex.conj_eq_iff_im.mpr ar,Complex.conj_eq_iff_im.mpr Jr] at Q
  have E:=A.actual_static_forced_global_unique T Q H
  intro r hr
  exact Complex.conj_eq_iff_im.mp (E hr)

#print axioms ActualHomogeneousJostData.actual_static_forced_real
end AdS4CFT3.Scalar.Thermal.Homogeneous
