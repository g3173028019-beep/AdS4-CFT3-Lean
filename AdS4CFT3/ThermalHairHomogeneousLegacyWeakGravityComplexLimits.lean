import AdS4CFT3.ThermalHairHomogeneousLegacyOriginalGravityJets

/-! # The actual original complexified gravity profile and its two ordinary first jets

The canonical fixed-coordinate gravity variation is the
ordinary derivative of D F_r of the same real first-order
family. Its radial companion is the genuine derivative
of the static background gravity, reaching its true
finite value at the regular horizon. Complexification is
only a real-linear readout convention, not an extra family.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

namespace LegacyQuarticCanonicalResponse
variable {R γ lam μ t h:ℝ} {m χ φ:QBFArealChart→ℝ}
    {I:LegacyQuarticPhysicalInputs R γ lam μ t h m χ φ}
    (C:LegacyQuarticCanonicalResponse I)
include C

theorem actual_weak_gravity_complex_base_limit:
    Tendsto (fun r=>(legacyOriginalGravity m χ t r:ℂ)) (𝓝[>]R) (𝓝 (C.J.k:ℂ)):=by
  apply (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (actual_gravity_profile_tip C.background C.horizon)).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact congrArg (fun x:ℝ=>(x:ℂ)) (C.actual_original_gravity_profile_match hr).symm

theorem actual_weak_gravity_complex_radial_jet {r:ℝ} (hr:R<r):
    HasDerivAt (fun x=>(legacyOriginalGravity m χ t x:ℂ))
      ((deriv (actualGravityProfile (legacyQuarticProblem R γ lam μ t h m χ φ)) r:ℝ):ℂ) r:=by
  let P:=legacyQuarticProblem R γ lam μ t h m χ φ
  apply (actual_gravity_profile_jet C.background hr).differentiableAt.hasDerivAt.ofReal_comp.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with x hx
  exact congrArg (fun z:ℝ=>(z:ℂ)) (C.actual_original_gravity_profile_match hx)

theorem actual_weak_gravity_complex_radial_limit:
    Tendsto (deriv (fun r=>(legacyOriginalGravity m χ t r:ℂ))) (𝓝[>]R)
      (𝓝 ((2*I.H.dH/R^2-2*C.J.k*(γ*R*I.H.pH^2):ℝ):ℂ)):=by
  apply (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (actual_gravity_profile_radial_slope_tip C.background C.horizon)).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (C.actual_weak_gravity_complex_radial_jet hr).deriv.symm


end LegacyQuarticCanonicalResponse

#print axioms LegacyQuarticCanonicalResponse.actual_weak_gravity_complex_radial_limit
end AdS4CFT3.Scalar.Thermal.Homogeneous
