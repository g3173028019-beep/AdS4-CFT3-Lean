import AdS4CFT3.HydroElectricRNDyonicHorizonObstruction
import AdS4CFT3.HydroElectricRNDyonicRegularDCPrimitive
/-!
# Existence of the regular stationary ingoing metric and photon on the full brane

The normalized ingoing metric k=δg_vi/r² and the spatial Maxwell
potential are given as ordinary finite quadratures in u=1/h−1/r.
Their boundary sources are zero, while the independent external drive
occurs in −v U ζ_i and v(−E_i+A_t ζ_i). Nothing is divided by n:
neutral plasmas at finite B are included. This is a linear, stationary
homogeneous boundary-value problem on the classical dyonic background.
-/
noncomputable section
set_option maxHeartbeats 355000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.CompactDC
open Flow Stationary Membrane
namespace EF

def metric (h n b:ℝ) (v j E Z:ℂ):ℝ→ℂ:=
  RegularDC.metric h⁻¹ (ellC h n b) (normalized h n b v j E Z)
def current (b:ℝ) (j Z:ℂ) (u:ℝ):ℂ:=j+(b:ℂ)*u*rot Z
def numerator (h n b:ℝ) (v j E Z:ℂ) (u:ℝ):ℂ:=
  let k:=metric h n b v j E Z u
  E-(n:ℂ)*u*Z-current b j Z u-(n:ℂ)*k-(b:ℂ)*rot k
def photon (h n b:ℝ) (v j E Z:ℂ):ℝ→ℂ:=
  RegularDC.fromUV h⁻¹ (RegularDC.photonSlope (ellC h n b) (numerator h n b v j E Z))

theorem metric_boundary {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) (v j E Z:ℂ):
    metric h n b v j E Z 0= -v ∧ metric h n b v j E Z h⁻¹=0:=by
  obtain ⟨H,B⟩:=RegularDC.metric_ends (inv_pos.mpr hp) (ellC h n b) (normalized h n b v j E Z)
  refine ⟨?_,B⟩;unfold metric
  rw [H,normalized_tip hp hot,ellC,(endpoint_lapse hp n b).1]
  field_simp [Complex.ofReal_ne_zero.mpr (hot_bound hp hot).2.ne'] <;>ring

theorem metric_smooth {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) (v j E Z:ℂ)
    {u:ℝ} (hu:u∈Icc 0 h⁻¹):DifferentiableAt ℝ (metric h n b v j E Z) u:=by
  exact (RegularDC.metric_deriv (inv_nonneg.mpr hp.le) hu (derivative_ell h n b u).ofReal_comp
    (fun _ hu=>analytic_source hp hot v j E Z hu)).differentiableAt

theorem same_lapse (h n b:ℝ):
    RegularDC.lapse (ellC h n b)=fun u=>(f h n b u:ℂ):=by ext u;simp [RegularDC.lapse,ellC,f]

theorem metric_ode {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) (E Z v:ℂ)
    (bal:balanced (entropy h) (temperature h n b) n b E Z v) {u:ℝ} (hu:u∈Icc 0 h⁻¹):
    let j:=ohm n b E v;let k:=metric h n b v j E Z
    (f h n b u:ℂ)*deriv k u-deriv (fun w=>(f h n b w:ℂ)) u*k u=
      (x h u:ℂ)^2*komar h n b v j E u+(f h n b u:ℂ)*Z:=by
  let j:=ohm n b E v
  have q:=RegularDC.realized (ell:=ellC h n b) (inv_nonneg.mpr hp.le) hu (derivative_ell h n b u).ofReal_comp
    (fun _ hu=>analytic_source hp hot v j E Z hu) ((true_no_log hp hot E Z v).mpr bal)
  rw [same_lapse] at q
  dsimp only
  calc
    _=(ellC h n b u)^2*normalized h n b v j E Z u:=q
    _=_:=by
      unfold normalized
      exact mul_div_cancel₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (ell_pos hp hot hu).ne'))

theorem photon_numerator_regular {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) (v j E Z:ℂ)
    {u:ℝ} (hu:u∈Icc 0 h⁻¹):DifferentiableAt ℝ (numerator h n b v j E Z) u:=by
  have K:=metric_smooth hp hot v j E Z hu
  have d:DifferentiableAt ℝ (fun x:ℝ=>(x:ℂ)) u:=Complex.ofRealCLM.differentiableAt
  exact (((((d.const_mul (n:ℂ)).mul_const Z).const_sub E).sub
    (((d.const_mul (b:ℂ)).mul_const (rot Z)).const_add j)).sub (K.const_mul (n:ℂ))).sub
    ((K.const_mul (-Complex.I)).const_mul (b:ℂ))

theorem horizon_ohm {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) (v j E Z:ℂ):
    numerator h n b v j E Z 0=0 ↔ j=ohm n b E v:=by
  simp only [numerator,metric_boundary hp hot v j E Z,current,Complex.ofReal_zero,mul_zero,zero_mul,sub_zero,
    add_zero];unfold ohm lorentz rot
  constructor <;>intro H <;>linear_combination (norm:=ring) -H

theorem photon_smooth {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) (v j E Z:ℂ)
    {u:ℝ} (hu:u∈Icc 0 h⁻¹):
    HasDerivAt (photon h n b v j E Z)
      (RegularDC.photonSlope (ellC h n b) (numerator h n b v j E Z) u) u:=by
  apply RegularDC.fromUV_deriv (inv_nonneg.mpr hp.le) _ hu
  apply RegularDC.photon_regular (fun w hw=>photon_numerator_regular hp hot v j E Z hw)
    (fun w _=>(analytic_ell h n b w).continuousAt.continuousWithinAt)
  exact fun w hw=>Complex.ofReal_ne_zero.mpr (ell_pos hp hot hw).ne'

theorem photon_ode {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) (v E Z:ℂ) {u:ℝ}
    (hu:u∈Icc 0 h⁻¹):
    let j:=ohm n b E v
    (f h n b u:ℂ)*deriv (photon h n b v j E Z) u=numerator h n b v j E Z u:=by
  let j:=ohm n b E v
  have P:=RegularDC.photon_product (ell:=ellC h n b) ((horizon_ohm hp hot v j E Z).mpr rfl)
    u (Complex.ofReal_ne_zero.mpr (ell_pos hp hot hu).ne')
  dsimp only;rw [(photon_smooth hp hot v j E Z hu).deriv]
  simpa only [same_lapse] using P

/-- All data are now functions of the two specified sources and the
bulk background, with no externally supplied solution, flux, subtraction
constant, or radial regularity assumption. -/
theorem driven_existence {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) (bn:b≠0) (E Z:ℂ):
    let s:=entropy h;let T:=temperature h n b
    let v:=velocity s T n b E Z;let j:=ohm n b E v
    let k:=metric h n b v j E Z;let a:=photon h n b v j E Z
    j=electricMatrix s T n b E Z ∧ heat s T v=thermalMatrix s T n b E Z ∧
    k 0= -v ∧ k h⁻¹=0 ∧ a h⁻¹=0 ∧
    ∀u∈Icc 0 h⁻¹,DifferentiableAt ℝ k u ∧ DifferentiableAt ℝ a u ∧
      ((f h n b u:ℂ)*deriv k u-deriv (fun w=>(f h n b w:ℂ)) u*k u=forcing h n b v j E Z u) ∧
      (f h n b u:ℂ)*deriv a u=E-(n:ℂ)*u*Z-current b j Z u-(n:ℂ)*k u-(b:ℂ)*rot (k u):=by
  let s:=entropy h;let T:=temperature h n b;let v:=velocity s T n b E Z;let j:=ohm n b E v
  have H:=unique_horizon_velocity bn s T n E Z;have B:=(H.2.2 v).mpr rfl
  have G:=metric_boundary hp hot v j E Z
  refine ⟨H.1,H.2.1,G.1,G.2,RegularDC.fromUV_boundary ..,?_⟩
  intro u hu
  exact ⟨metric_smooth hp hot v j E Z hu,(photon_smooth hp hot v j E Z hu).differentiableAt,
    metric_ode hp hot E Z v B hu,photon_ode hp hot v E Z hu⟩

end EF
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.CompactDC
