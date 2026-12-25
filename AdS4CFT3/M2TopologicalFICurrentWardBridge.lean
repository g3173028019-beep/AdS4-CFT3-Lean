import AdS4CFT3.M2UnitGNOCurrentLimitCore
import AdS4CFT3.CenteredStressLimit
/-! # Unconditional localized boundary coefficient for the Hopf topological current
The exact diagonal FI normalization comes from the opposite CS Fresnel
phases. The only large-rank input here is the pre-existing unsmeared
one-mass Hessian theorem, not a derivative of the limiting free energy.
Identifying the normalized S³ Ward observable with the microscopic current
uses the stated standard supersymmetric current multiplet Ward identity.
No bulk Maxwell data enters this calculation. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.MassGas.TwoSource
open Oscillatory QuantumGas Mirror Real MeasureTheory Filter

theorem topological_tau_limit {k:ℕ}(hk:0<k):
    Tendsto (fun n:ℕ=>localizedTauTop k n/Tilt.size n) atTop
      (𝓝 (16*sqrt (2*(k:ℝ))/(3*π*(k:ℝ)^2))) :=
  all_level_topological_tau_of_axial hk (Centered.hessian_limit hk)

/-- Two-point convention ⟨Jμ(x) Jν(0)⟩ = CJ Iμν/|x|⁴ and τ=4π² CJ. -/
theorem topological_position_current_limit {k:ℕ}(hk:0<k):
    Tendsto (fun n:ℕ=>(localizedTauTop k n/(4*π^2))/Tilt.size n) atTop
      (𝓝 (4*sqrt (2*(k:ℝ))/(3*π^3*(k:ℝ)^2))) :=
  all_level_position_current_of_axial hk (Centered.hessian_limit hk)

/-- The current may instead be supplied in a CFT's intrinsic two-point
convention. Only the normalized supersymmetric Ward identity is assumed. -/
theorem true_CFT_unit_charge_limit {k:ℕ}(hk:0<k)(CJ:ℕ→ℝ)
    (ward:∀n,4*π^2*CJ n=localizedTauTop k n):
    Tendsto (fun n:ℕ=>CJ n/Tilt.size n) atTop
      (𝓝 (4*sqrt (2*(k:ℝ))/(3*π^3*(k:ℝ)^2))) :=
  all_level_intrinsic_current_of_axial hk (Centered.hessian_limit hk) CJ ward

/-- Calibrates the very partition whose Ward derivative is used above.
This avoids interpreting the two displacements as unrelated trial R-charges. -/
theorem original_FI_current_dictionary {k:ℕ}(hk:0<k)(n:ℕ)(ξ:ℝ):
    Tendsto (originalTopologicalAbel k n ξ) (𝓝[>] 0)
      (𝓝 (spectralTwoMass k n ((2/(k:ℝ))*ξ) ((2/(k:ℝ))*ξ))) :=
  sphere_dictionary_of_original hk n ξ

#print axioms topological_tau_limit
#print axioms true_CFT_unit_charge_limit
end AdS4CFT3.MassGas.TwoSource
