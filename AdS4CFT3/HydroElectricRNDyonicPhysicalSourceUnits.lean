import AdS4CFT3.HydroElectricRNDyonicLongitudinalTraces
import Mathlib.Tactic.Linarith
/-!
# Eliminating the laboratory normalizations in the EJL sourced rows

In the electric representative, Fourier data in the EJL convention
are q=k/μ, w=ω/μ. At r_h=1 let a=Q², ν=a/μ and s=−iω. The independent
Maxwell source is z=a q(q a_t+w a_x). The corresponding physical
electric field and normalized spatial current leave just αβ=−(a/μ²)s
in the canonical rotated energy response. This identity involves no
choice of the square-root branch k=±√K.
-/
noncomputable section
open Complex
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal.LabUnits

def nu (a μ:ℂ):ℂ:=a/μ
def source (a μ q:ℂ):ℂ:= -I*nu a μ*q
def current (q w:ℂ):ℂ:= -(w/q)
def contact (μ K q w:ℂ):ℂ:=μ*w/(2*q*K)
def phase (μ w:ℂ):ℂ:= -I*μ*w
def field (μ q w at_ ax:ℂ):ℂ:=I*μ*(q*at_+w*ax)
def gain (a μ:ℝ):ℝ:=a/μ^2

theorem electric (a q w at_ ax:ℂ) {μ:ℂ} (hn:μ≠0):
    a*q*(q*at_+w*ax)=source a μ q*field μ q w at_ ax:=
  electric_source hn q w at_ ax

theorem metric_current {μ K q w h j J:ℂ} (q0:q≠0) (k0:K≠0):
    q*J=w*(-j-μ*(-h/K)/2) ↔ J=current q w*j+contact μ K q w*h:=by
  unfold current contact
  constructor <;> intro eq <;> field_simp [q0,k0] at eq ⊢ <;> linear_combination (norm:=ring) eq

theorem physical_gain {a μ:ℝ} (a0:0<a) (μ0:μ≠0):
    0<gain a μ ∧ (μ:ℂ)*nu a μ=(a:ℂ):=by
  refine ⟨div_pos a0 (sq_pos_of_ne_zero μ0),?_⟩
  unfold nu;field_simp [Complex.ofReal_ne_zero.mpr μ0]

theorem full_calibration {a μ:ℝ} (a0:0<a) (μ0:μ≠0) {K q:ℂ} (q0:q≠0) (K0:K≠0) (w:ℂ):
    let α:=source a μ q
    let β:=current q w
    let δ:=contact μ K q w
    α*β= -(gain a μ:ℂ)*phase μ w ∧ α*δ= -(α*β)*(μ:ℂ)/(2*K) ∧
    (μ:ℂ)*nu a μ=(a:ℂ) ∧ nu a μ≠0 ∧ 0<gain a μ:=by
  have z:=Complex.ofReal_ne_zero.mpr μ0
  have cal:=physical_gain a0 μ0
  dsimp only
  refine ⟨?_,?_,cal.2,div_ne_zero (Complex.ofReal_ne_zero.mpr a0.ne') z,cal.1⟩
  · unfold source nu current phase gain;push_cast;field_simp [z,q0] <;>ring
  · unfold source nu current contact;field_simp [z,q0,K0] <;>ring

theorem reverse_wavevector {a μ K q w:ℂ}:
    source a μ (-q)= -source a μ q ∧ current (-q) w= -current q w ∧
    contact μ K (-q) w= -contact μ K q w:=by
  unfold source current contact;constructor
  · ring
  · constructor <;> simp [div_neg,neg_mul,mul_neg]

/-- At horizon and curvature radius equal to one the EJL gauge-field
normalization of the electric
RN μ=Q normalization sets the gain identically to one. The same
gain is inherited by the whole duality orbit, including its pure
magnetic representative, which no longer has chemical potential Q. -/
theorem representative {a μ:ℝ} (a0:0<a) (rn:μ^2=a):
    μ≠0 ∧ gain a μ=1:=by
  have m:μ≠0:=by intro z;rw [z,zero_pow (by norm_num)] at rn;linarith
  exact ⟨m,by unfold gain;rw [rn,div_self a0.ne']⟩

/-- The Einstein–Maxwell DC dictionary elsewhere in the project writes
the chemical potential and magnetic induction in the −F²/4 convention:
the electric representative is μ_lab=2 μ_EJL. The equality below does
not identify the laboratory μ of a rotated state with total Q. -/
theorem gauge_normalizations {a muE:ℝ} (a0:0<a) (h:muE^2=a):
    (2*muE)^2=4*a ∧ gain a (2*muE)=1/4 ∧ gain a muE=1:=by
  obtain ⟨n,g⟩:=representative a0 h
  have q:(2*muE)^2=4*a:=by rw [←h];ring
  refine ⟨q,?_,g⟩;unfold gain;rw [q];field_simp [a0.ne'] <;> ring

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal.LabUnits
