import AdS4CFT3.ThermalHairHomogeneousActualStaticTemperature
import AdS4CFT3.ThermalHairHomogeneousActualStaticBoundaryMetric

/-!
# Actual static canonical-ensemble zero modes and source determinant

The independent source-free fixed-temperature static
mode exists exactly when the genuine two-control
thermal source determinant vanishes. The mode has
nonzero true tip data, not a pure lapse rescaling:
the physical boundary-time normalization removes
that residual constant. If J is nonzero its moving
horizon blackening trace is nonzero, whereas if a
is nonzero its regular scalar field is nonzero.
These are true static thermodynamic perturbations,
distinct from the constrained dynamical zero
frequency at fixed horizon radius.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

def actualCanonicalStaticZeroMode
    (P:PhysicalWeylProblem) (k κ:ℝ):Prop:=
  ∃a J α β uH:ℂ,∃v ρ:ℝ→ℂ,
    (a≠0∨J≠0)∧ActualStaticMetricSolution P a J α β uH v ρ∧(κ:ℂ)*α-β=0∧
    Tendsto (fun r=>(actualStaticGravityVariation P J v ρ r+
      ((deriv (actualGravityProfile P) r:ℝ):ℂ)*(2*J/((k:ℂ)*(P.R:ℂ))))/(4*(Real.pi:ℂ)))
      (𝓝[>]P.R) (𝓝 0)

theorem actual_static_nonzero_controls_genuine_field
    {P:PhysicalWeylProblem} (B:WeylBackground P)
    {k d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    {a J α β uH:ℂ} {v ρ:ℝ→ℂ} (H:ActualStaticMetricSolution P a J α β uH v ρ)
    (N:a≠0∨J≠0):
    ∃r>P.R,v r≠0∨actualStaticBlackeningVariation P J v r≠0:=by
  by_contra no
  push_neg at no
  have V0:Tendsto v (𝓝[>]P.R) (𝓝 0):=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (no r hr).1.symm)
  have V:Tendsto v (𝓝[>]P.R) (𝓝 a):=H.scalar.volterra.horizon ▸
    H.scalar.volterra.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have a0:=tendsto_nhds_unique V V0
  have F0:Tendsto (actualStaticBlackeningVariation P J v) (𝓝[>]P.R) (𝓝 0):=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (no r hr).2.symm)
  have J0:=tendsto_nhds_unique (actual_static_blackening_variation_tip B T H.scalar) F0
  have j0:J=0:=by
    have p:=Complex.ofReal_ne_zero.mpr T.radius.ne'
    have d:=Complex.ofReal_ne_zero.mpr T.lapseTipPos.ne'
    have E: -2*J=0:=(div_eq_zero_iff.mp J0).resolve_right (mul_ne_zero p d)
    exact (mul_eq_zero.mp E).resolve_left (by norm_num)
  exact N.elim (fun n=>n a0) (fun n=>n j0)

#print axioms actual_static_nonzero_controls_genuine_field
end AdS4CFT3.Scalar.Thermal.Homogeneous
