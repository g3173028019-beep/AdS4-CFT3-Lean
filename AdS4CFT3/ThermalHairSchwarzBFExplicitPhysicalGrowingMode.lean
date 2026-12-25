import AdS4CFT3.ThermalHairSchwarzBFExplicitOriginalKG
import AdS4CFT3.ThermalHairSchwarzBFExplicitRobinUV
import AdS4CFT3.ThermalHairSchwarzBFExplicitRobinRegularTip

/-!
# A complete explicit physical positive-growth Robin eigenmode

At the actual unit-horizon hyperbolic Schwarzschild black hole,
the nonexceptional λ=1/4 BF harmonic admits z=1 with nonzero regular
advanced scalar amplitude, no metric perturbation, and vanishing
physical Robin source κ α−β at κ=log μ. This is an explicit unstable
homogeneous solution in that harmonic, rather than an inference from
a negative variational trial. It never satisfies the Dirichlet
BF source α=0. Existence of that angular eigenvalue on the chosen
compact surface is the usual external spectral input.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.ExplicitRobin
open Set Filter Real
open scoped Topology

def optical (r : ℝ):=log (phase r)

theorem actual_optical_jet {r : ℝ} (h : 1<r):HasDerivAt optical (1/f r) r:=by
  have p:=phase_positive h
  apply ((Real.hasDerivAt_log p.ne').comp r (phase_jet h)).congr_deriv
  field_simp [p.ne',(background_pos h).2.1.ne']

theorem phase_is_optical {r : ℝ} (h : 1<r):exp (optical r)=phase r:=exp_log (phase_positive h)

theorem actual_advanced_normal {r : ℝ} (h : 1<r):
    scalarNormal r=r^2*phase r*(f r*deriv advanced r+advanced r):=by
  have p:=background_pos h
  have e:scalarNormal r/(r^2*f r)=phase r/f r*advanced r+phase r*deriv advanced r:=
    (scalar_first_row h).unique (actual_horizon_jets h)
  have E:=(div_eq_iff (mul_ne_zero (pow_ne_zero 2 p.1.ne') p.2.1.ne')).mp e
  linear_combination (norm:=field_simp [p.1.ne',p.2.1.ne'] <;> ring) E

theorem normal_reading_from_original {r : ℝ} (h : 1<r):
    bfNormal r=r*sqrt r*((3/2)*scalar r+scalarNormal r/(r*f r)):=by
  obtain ⟨rp,fp,tp⟩:=background_pos h
  have e:=sq_sqrt rp.le
  dsimp [bfNormal,scalarNormal];field_simp [rp.ne',fp.ne'];ring_nf;rw [e];ring

theorem actual_strong_scalar_boundary {μ : ℝ} (mp : 0<μ):
    Tendsto (fun r : ℝ=>r*sqrt r*scalar r-2*log (r/μ)) atTop (𝓝 (2*log μ)) ∧
    Tendsto (fun r : ℝ=>log (r/μ)*(r*sqrt r*((3/2)*scalar r+scalarNormal r/(r*f r))-2)) atTop (𝓝 0):=by
  constructor
  · apply (exact_bf_finite mp).congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with r h
    rw [actual_scalar_from_master h]
  · apply (exact_bf_strong mp).congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with r h
    rw [normal_reading_from_original h]

/-- All endpoint and original differential equations of the scalar-only
unit-radius mode, with the exterior nontriviality and regular future
branch explicitly checked. The vacuum metric constraints vanish by
the separate uncoupled-row theorem. -/
theorem complete_robin_growth {μ : ℝ} (mp : 0<μ) :
    (∀r>1,HasDerivAt scalar (scalarNormal r/(r^2*f r)) r ∧
      HasDerivAt scalarNormal ((r^2/f r+1/4-9*r^2/4)*scalar r) r ∧ 0<scalar r ∧
      HasDerivAt optical (1/f r) r ∧ scalar r=exp (optical r)*advanced r ∧
      scalarNormal r=r^2*exp (optical r)*(f r*deriv advanced r+advanced r)) ∧
    Tendsto advanced (𝓝[>](1:ℝ)) (𝓝 2) ∧
    Tendsto (deriv advanced) (𝓝[>](1:ℝ)) (𝓝 (deriv advanced 1)) ∧
    Tendsto (fun r : ℝ=>r*sqrt r*scalar r-2*log (r/μ)) atTop (𝓝 (2*log μ)) ∧
    Tendsto (fun r : ℝ=>log (r/μ)*(r*sqrt r*((3/2)*scalar r+scalarNormal r/(r*f r))-2)) atTop (𝓝 0) ∧
    (log μ)*2-2*log μ=0 ∧ (2:ℝ)≠0:=by
  refine ⟨?_,genuine_tip_limits.1,genuine_tip_limits.2,(actual_strong_scalar_boundary mp).1,
    (actual_strong_scalar_boundary mp).2,by ring,by norm_num⟩
  intro r h
  rw [phase_is_optical h]
  exact ⟨scalar_first_row h,scalar_second_row h,nonzero_exterior h,actual_optical_jet h,
    physical_ingoing_factor h,actual_advanced_normal h⟩

#print axioms complete_robin_growth
end AdS4CFT3.Scalar.Thermal.BF.ExplicitRobin
