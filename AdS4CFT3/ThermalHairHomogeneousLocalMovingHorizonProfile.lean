import AdS4CFT3.ThermalHairHomogeneousMovingCompactHorizonTerminal

/-! # A genuine moving horizon field profile, including the true nearby terminal

The local profile is required to represent the actual field
on the entire moving near-horizon exterior interval for
every sufficiently nearby parameter. This makes its terminal
a genuine physical limit along the nonlinear path, not just
a collection of fixed-radius germs at the base parameter.
The Banach parameter derivative is ordinary first order and
only the relevant frozen interior differentiability is used.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open scoped Topology

structure LocalMovingHorizonProfile (t:ℝ) (rH:ℝ→ℝ) (F:ℝ→ℝ→ℂ) where
  outer : ℝ
  nonempty : rH t<outer
  path : ℝ→C(PhysicalCompactInterval,ℂ)
  jet : C(PhysicalCompactInterval,ℂ)
  parameter : HasDerivAt path jet t
  represents : ∀ᶠ s in 𝓝 t,∀r∈Ioo (rH s) outer,F s r=path s (movingPhysicalCompactCoordinate rH s r)
  smooth : ∀r∈Ioo (rH t) outer,DifferentiableAt ℝ (frozenPhysicalCompactProfile (path t))
    (physicalArealCompactCoordinate (rH t) r)

namespace LocalMovingHorizonProfile
variable {t:ℝ} {rH:ℝ→ℝ} {F:ℝ→ℝ→ℂ} (Q:LocalMovingHorizonProfile t rH F)

def terminal (s:ℝ):ℂ:=Q.path s physicalCompactHorizon

theorem terminal_jet:HasDerivAt Q.terminal (Q.jet physicalCompactHorizon) t:=
  fixed_BF_profile_evaluation_jet Q.parameter _

theorem fixed_radius_representation (D:ContinuousAt rH t):
    ∀r∈Ioo (rH t) Q.outer,∀ᶠ s in 𝓝 t,F s r=Q.path s (movingPhysicalCompactCoordinate rH s r):=by
  intro r hr
  filter_upwards [Q.represents,D.eventually (Iio_mem_nhds hr.1)] with s E hs
  exact E r ⟨hs,hr.2⟩

theorem actual_moving_horizon_terminal_limit
    (D:ContinuousAt rH t) (Rp:0<rH t):
    ∀ᶠ s in 𝓝 t,Tendsto (F s) (𝓝[>]rH s) (𝓝 (Q.terminal s)):=by
  filter_upwards [Q.represents,D.eventually (Ioi_mem_nhds Rp),D.eventually (Iio_mem_nhds Q.nonempty)] with s E P B
  have U:=movingPhysicalCompactCoordinate_horizon (R:=rH) (t:=s) P
  apply ((Q.path s).continuous.continuousAt.tendsto.comp U).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds B)] with r hr hB
  exact (E r ⟨hr,hB⟩).symm

theorem terminal_base_value (D:ContinuousAt rH t) (Rp:0<rH t) {v:ℂ}
    (L:Tendsto (F t) (𝓝[>]rH t) (𝓝 v)):
    Q.terminal t=v:=
  tendsto_nhds_unique (Q.actual_moving_horizon_terminal_limit D Rp).self_of_nhds L

theorem terminal_complex_derivative {δR:ℝ}
    (D:HasDerivAt rH δR t) (Rp:0<rH t) {pH wH:ℂ}
    (N:Tendsto (deriv (F t)) (𝓝[>]rH t) (𝓝 pH))
    (W:Tendsto (fun r=>deriv (fun s=>F s r) t) (𝓝[>]rH t) (𝓝 wH)):
    HasDerivAt Q.terminal (wH+δR • pH) t:=
  moving_compact_horizon_terminal_complex_jet D Rp Q.nonempty Q.parameter
    (Q.fixed_radius_representation D.continuousAt) Q.smooth N W

end LocalMovingHorizonProfile

#print axioms LocalMovingHorizonProfile.actual_moving_horizon_terminal_limit
#print axioms LocalMovingHorizonProfile.terminal_complex_derivative
end AdS4CFT3.Scalar.Thermal.Homogeneous
