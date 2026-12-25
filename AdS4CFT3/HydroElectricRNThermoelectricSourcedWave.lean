import AdS4CFT3.HydroElectricRNThermoelectricMomentumWave
/-!
# A two-source retarded photon--metric wave at k=0

A finite homogeneous boundary metric shift is a regular time-dependent
spatial coordinate transformation of the ingoing brane. In the reduced
equations it adds a constant to j(u) and changes the *measured* radial
electric flux by −ρv. Rescaling the normalized incoming photon and
retaining this constant realizes both independent electric and thermal
sources with the same bulk field, not two independent boundary ansätze.
-/
noncomputable section
set_option maxHeartbeats 350000
open Real Complex Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Thermoelectric

def sourceA (μ ω:ℝ) (E Z:ℂ):ℂ:=(E-(μ:ℂ)*Z)/(I*ω)
def sourceV (ω:ℝ) (Z:ℂ):ℂ:=Z/(I*ω)
def amplitude {a:ℝ} (an:0≤a) (hot:a<3) (μ ω:ℝ) (E Z:ℂ):ℂ:=sourceA μ ω E Z/DC.source an hot ω
def photon {a:ℝ} (an:0≤a) (hot:a<3) (ω:ℝ) (c:ℂ) (u:ℝ):ℂ:=c*DC.psi an hot ω u
def metric {a:ℝ} (an:0≤a) (hot:a<3) (ρ ω:ℝ) (c v:ℂ) (u:ℝ):ℂ:=c*DC.grav an hot ρ ω u+v

theorem component_derivatives {a ω u:ℝ} (an:0≤a) (hot:a<3) (hw:|ω|<DC.radius a) (hu:u∈Ioo (0:ℝ) 1)
    (ρ:ℝ) (c v:ℂ):
    deriv (photon an hot ω c) u=c*deriv (DC.psi an hot ω) u ∧
    deriv (metric an hot ρ ω c v) u=c*deriv (DC.grav an hot ρ ω) u := by
  exact ⟨((DC.psiD an hot hw hu).differentiableAt.hasDerivAt.const_mul c).deriv,
    (((DC.gravD an hot ρ ω u).differentiableAt.hasDerivAt.const_mul c).add_const v).deriv⟩

theorem bulk_two_source {a ρ ω u:ℝ} (an:0≤a) (hot:a<3) (charge:ρ^2=4*a) (wn:ω≠0)
    (hw:|ω|<DC.radius a) (hu:u∈Ioo (0:ℝ) 1) (c v:ℂ) :
    let X:=photon an hot ω c;let H:=metric an hot ρ ω c v
    deriv (fun t=>(AdS4CFT3.Planar.f a t:ℂ)*deriv X t) u+2*I*ω*deriv X u-(ρ:ℂ)*deriv H u=0 ∧
    (-I*(ω:ℂ))*(deriv H u/(u:ℂ)^2)=(ρ:ℂ)*((-I*ω)*X u):=by
  dsimp only
  have P:=DC.actual_coupled an hot charge wn hw hu
  have D:=component_derivatives an hot hw hu ρ c v
  have S:=((DC.solves an hot hw hu).differentiableAt.hasDerivAt.const_mul c)
  have e:(fun t=>(AdS4CFT3.Planar.f a t:ℂ)*deriv (photon an hot ω c) t)=ᶠ[𝓝 u]
      (fun t=>c*((AdS4CFT3.Planar.f a t:ℂ)*deriv (DC.psi an hot ω) t)):=by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with t ht;rw [(component_derivatives an hot hw ht ρ c v).1];ring
  rw [(S.congr_of_eventuallyEq e).deriv,D.1,D.2]
  constructor
  · linear_combination (norm:=ring) c*P.1
  · unfold photon;linear_combination (norm:=ring) c*P.2

theorem source_normalization {a μ ω:ℝ} (an:0≤a) (hot:a<3) (hw:|ω|<DC.radius a) (wn:ω≠0)
    (ρ:ℝ) (E Z:ℂ):
    let c:=amplitude an hot μ ω E Z;let v:=sourceV ω Z
    let X:=photon an hot ω c 0;let H:=metric an hot ρ ω c v 0
    I*ω*(X+(μ:ℂ)*H)=E ∧ I*ω*H=Z:=by
  dsimp only;have src:=DC.boundary_nonzero an hot hw;have wc:((ω:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr wn
  simp only [photon,amplitude,DC.psi,DC.mode0,Complex.ofReal_one,one_mul,DC.reducedMode,metric,
    DC.grav,intervalIntegral.integral_same,mul_zero,zero_add]
  change I*↑ω*(sourceA μ ω E Z/DC.source an hot ω*DC.source an hot ω+ ↑μ*sourceV ω Z)=E ∧
    I*↑ω*sourceV ω Z=Z
  unfold sourceA sourceV;constructor <;>field_simp [src,wc,Complex.I_ne_zero] <;>ring

def current {a:ℝ} (an:0≤a) (hot:a<3) (ρ ω:ℝ) (c v:ℂ) (u:ℝ):ℂ:=
  (AdS4CFT3.Planar.f a u:ℂ)*deriv (photon an hot ω c) u+I*ω*photon an hot ω c u-(ρ:ℂ)*metric an hot ρ ω c v u

theorem shifted_flux {a ω u:ℝ} (an:0≤a) (hot:a<3) (hw:|ω|<DC.radius a) (hu:u∈Ioo (0:ℝ) 1)
    (ρ:ℝ) (c v:ℂ):
    current an hot ρ ω c v u=c*DC.density an hot ρ ω u-(ρ:ℂ)*v := by
  unfold current;rw [(component_derivatives an hot hw hu ρ c v).1];unfold photon metric DC.density;ring

theorem measured_electric {a ρ μ ω:ℝ} (an:0≤a) (hot:a<3) (hw:|ω|<DC.radius a) (wn:ω≠0)
    (E Z:ℂ):
    Tendsto (current an hot ρ ω (amplitude an hot μ ω E Z) (sourceV ω Z))
      (𝓝[>]0) (𝓝 (DC.optical an hot 1 ω*(E-(μ:ℂ)*Z)-(ρ:ℂ)*sourceV ω Z)) := by
  let c:=amplitude an hot μ ω E Z;let v:=sourceV ω Z
  have d:=DC.boundary_flux an hot hw ρ
  have J:=((d.const_mul c).sub_const ((ρ:ℂ)*v))
  have src:=DC.boundary_nonzero an hot hw;have wc:=Complex.ofReal_ne_zero.mpr wn
  have K:=DC.kubo_value (g:=1) an hot hw wn
  simp only [Complex.ofReal_one,one_pow,inv_one,one_mul] at K
  have h:c*DC.J0 an hot ω=DC.optical an hot 1 ω*(E-(μ:ℂ)*Z):=by
    rw [←K];unfold c amplitude sourceA;field_simp [src,wc,I_ne_zero] <;>ring
  rw [h] at J;apply J.congr';filter_upwards [AdS4CFT3.Planar.left_end] with u hu
  exact (shifted_flux an hot hw ⟨hu.1,hu.2⟩ ρ c v).symm

end AdS4CFT3.Planar.Hydro.FluidGravity.Thermoelectric
