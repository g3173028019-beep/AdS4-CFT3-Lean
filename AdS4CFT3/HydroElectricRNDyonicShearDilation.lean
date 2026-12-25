import AdS4CFT3.HydroElectricRNDyonicShearIsospectral
/-!
# Conformal dilation of the magnetized spin-two exterior

Scale horizon, radial coordinate and frequency with weight one, electric
density and magnetic field with weight two. This transports the actual
measured EF differential operator as well as its radial momentum. In
particular no frequency-dependent ansatz for a putative boundary Green
function is needed to restore a physical horizon radius.
-/
noncomputable section
open Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear
open CompactDC.SpinTwo Flow
namespace Scale

theorem mass_weight {a h:ℝ} (a0:a≠0) (h0:h≠0) (n b:ℝ):
    mass (a*h) (a^2*n) (a^2*b)=a^3*mass h n b:=by
  unfold mass;field_simp [a0,h0] <;>ring

theorem geometry {a h r:ℝ} (a0:a≠0) (h0:h≠0) (r0:r≠0) (n b:ℝ):
    black (a*h) (a^2*n) (a^2*b) (a*r)=a^2*black h n b r ∧
    U1 (a*h) (a^2*n) (a^2*b) (a*r)=a*U1 h n b r:=by
  unfold black U1;rw [mass_weight a0 h0]
  constructor <;>field_simp [a0,h0,r0] <;>ring

theorem thermodynamics {a h:ℝ} (a0:a≠0) (h0:h≠0) (n b:ℝ):
    temperature (a*h) (a^2*n) (a^2*b)=a*temperature h n b ∧
    entropy (a*h)=a^2*entropy h:=by
  unfold temperature entropy
  constructor <;>field_simp [a0,h0,Real.pi_ne_zero] <;>ring

theorem principal {a:ℝ} (a0:a≠0) (r U V:ℝ) (w y p q:ℂ):
    ef (a*r) (a^2*U) (a*V) ((a:ℂ)*w) y (p/(a:ℂ)) (q/(a:ℂ)^2)=
      (a:ℂ)^2*ef r U V w y p q:=by
  unfold ef;push_cast;field_simp [Complex.ofReal_ne_zero.mpr a0] <;>ring

def pull (a:ℝ) (Y:ℝ→ℂ) (r:ℝ):ℂ:=Y (r/a)

theorem first {a r:ℝ} {Y:ℝ→ℂ} (D:DifferentiableAt ℝ Y (r/a)):
    HasDerivAt (pull a Y) (deriv Y (r/a)/(a:ℂ)) r:=by
  have H:=D.hasDerivAt.scomp r ((hasDerivAt_id' r).div_const a)
  apply H.congr_deriv
  simp [Complex.real_smul,div_eq_inv_mul,mul_comm]

theorem shell_scale {a h n b:ℝ} {w:ℂ} {Y:ℝ→ℂ}
    (ap:0<a) (hp:0<h) (S:shell h n b w Y):
    shell (a*h) (a^2*n) (a^2*b) ((a:ℂ)*w) (pull a Y):=by
  intro r hr
  have inside:h<r/a:=(lt_div_iff₀ ap).mpr (by simpa [mul_comm] using hr)
  have rp:0<r/a:=hp.trans inside
  obtain ⟨D,E,F⟩:=S (r/a) inside
  have d:=first (a:=a) D
  have e:HasDerivAt (deriv (pull a Y)) (deriv (deriv Y) (r/a)/(a:ℂ)^2) r:=by
    have Q:HasDerivAt (fun y:ℝ=>pull a (deriv Y) y/(a:ℂ))
        ((deriv (deriv Y) (r/a)/(a:ℂ))/(a:ℂ)) r:=(first (a:=a) E).div_const _
    have near:deriv (pull a Y)=ᶠ[𝓝 r] fun y=>pull a (deriv Y) y/(a:ℂ):=by
      filter_upwards [Ioi_mem_nhds hr] with y hy
      have j:h<y/a:=(lt_div_iff₀ ap).mpr (by simpa [mul_comm] using hy)
      exact (first (a:=a) (S _ j).1).deriv
    have Q':=Q.congr_of_eventuallyEq near
    apply Q'.congr_deriv
    field_simp [Complex.ofReal_ne_zero.mpr ap.ne'] <;>ring
  refine ⟨d.differentiableAt,e.differentiableAt,?_⟩
  have R:a*(r/a)=r:=by field_simp
  obtain ⟨L,G⟩:=geometry ap.ne' hp.ne' rp.ne' n b
  rw [R] at L G
  rw [d.deriv,e.deriv,L,G]
  have P:=principal ap.ne' (r/a) (black h n b (r/a)) (U1 h n b (r/a)) w
    (Y (r/a)) (deriv Y (r/a)) (deriv (deriv Y) (r/a))
  rw [R,F,mul_zero] at P
  exact P

theorem momentum_scale {a h n b r:ℝ} {w:ℂ} {Y:ℝ→ℂ}
    (ap:0<a) (hp:0<h) (hr:h<r) (S:shell h n b w Y):
    flux (a*h) (a^2*n) (a^2*b) ((a:ℂ)*w) (pull a Y) (a*r)=
      (a:ℂ)^3*flux h n b w Y r:=by
  have R:a*r/a=r:=by field_simp
  have d:DifferentiableAt ℝ Y (a*r/a):=R.symm ▸ (S r hr).1
  unfold flux;rw [(first (a:=a) d).deriv,(geometry ap.ne' hp.ne' (hp.trans hr).ne' n b).1]
  unfold pull;rw [R];push_cast;field_simp [Complex.ofReal_ne_zero.mpr ap.ne'] <;>ring

end Scale
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear
