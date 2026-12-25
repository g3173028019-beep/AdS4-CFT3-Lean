import AdS4CFT3.HydroElectricRNDyonicHorizonCurrents
/-!
# Finite-field electrical and heat transport from the two horizon fluxes

E and Z are the electric field and the dimensionless thermal force
Z=−∇T/T. R(x,y)=(y,−x); the sign of each Hall entry follows this
orientation. No division by the electric density occurs at fixed
electric source. The only singular clean magnetotransport limit here
is B=0. Identifying membrane currents with boundary transport, rather
than the raw boundary fluxes, requires a separate radial calculation.
-/
noncomputable section
set_option maxHeartbeats 350000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Membrane
open Stationary

def planar (x y:ℝ):ℂ:=(x:ℂ)+(y:ℂ)*Complex.I
theorem from_components (p:ℂ):planar p.re p.im=p:=Complex.re_add_im p
def resistance (n b:ℝ):ℝ:=n^2+b^2
def lorentz (n b:ℝ):ℂ:=(n:ℂ)-(b:ℂ)*Complex.I
def ohm (n b:ℝ) (E v:ℂ):ℂ:=E+lorentz n b*v
def heat (s T:ℝ) (v:ℂ):ℂ:=(T:ℂ)*s*v

theorem from_horizon_tensor {h:ℝ} (hp:0<h) (n b:ℝ) (E v p d:ℂ):
    planar (deriv (electricFlux h n b E.re E.im v.re v.im p.re p.im 2) 0)
      (deriv (electricFlux h n b E.re E.im v.re v.im p.re p.im 3) 0)=ohm n b E v ∧
    let κ:=4*Real.pi*temperature h n b
    planar (deriv (heatFlux h κ v.re v.im d.re d.im 2) 0)
      (deriv (heatFlux h κ v.re v.im d.re d.im 3) 0)=heat (entropy h) (temperature h n b) v:=by
  have e:=electric_horizon hp n b E.re E.im v.re v.im p.re p.im
  have q:=komar_horizon hp n b v.re v.im d.re d.im
  dsimp only at q ⊢;rw [e.1.deriv,e.2.deriv,q.1.deriv,q.2.deriv]
  constructor <;>apply Complex.ext <;>simp [planar,ohm,lorentz,heat,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im] <;>ring

theorem positive_resistance {b:ℝ} (bn:b≠0) (n:ℝ):0<resistance n b:=add_pos_of_nonneg_of_pos (sq_nonneg n) (sq_pos_of_ne_zero bn)
theorem lorentz_inverse {b:ℝ} (bn:b≠0) (n:ℝ):
    lorentz n b*((n:ℂ)+(b:ℂ)*Complex.I)=(resistance n b:ℂ) ∧ lorentz n b≠0:=by
  have eq:lorentz n b*((n:ℂ)+(b:ℂ)*Complex.I)=(resistance n b:ℂ):=by
    unfold lorentz resistance;push_cast;linear_combination (norm:=ring) -(b:ℂ)^2*Complex.I_sq
  refine ⟨eq,?_⟩;intro h;rw [h,zero_mul] at eq
  exact (Complex.ofReal_ne_zero.mpr (positive_resistance bn n).ne') eq.symm

def electricMatrix (s T n b:ℝ) (E Z:ℂ):ℂ:=(n/b:ℝ)*rot E+(T*s/b:ℝ)*rot Z
def velocity (s T n b:ℝ) (E Z:ℂ):ℂ:=rot E/(b:ℂ)+(T*s/resistance n b:ℝ)*(Z+(n/b:ℝ)*rot Z)
def thermalMatrix (s T n b:ℝ) (E Z:ℂ):ℂ:=
  (T*s/b:ℝ)*rot E+(s^2*T^2/resistance n b:ℝ)*(Z+(n/b:ℝ)*rot Z)

def balanced (s T n b:ℝ) (E Z v:ℂ):Prop:=(n:ℂ)*E+(T:ℂ)*s*Z+(b:ℂ)*rot (ohm n b E v)=0

theorem unique_horizon_velocity {b:ℝ} (bn:b≠0) (s T n:ℝ) (E Z:ℂ):
    ohm n b E (velocity s T n b E Z)=electricMatrix s T n b E Z ∧
    heat s T (velocity s T n b E Z)=thermalMatrix s T n b E Z ∧
    ∀v:ℂ,balanced s T n b E Z v ↔ v=velocity s T n b E Z:=by
  have d:((resistance n b:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (positive_resistance bn n).ne'
  have b0:=Complex.ofReal_ne_zero.mpr bn
  have i:ohm n b E (velocity s T n b E Z)=electricMatrix s T n b E Z:=by
    unfold ohm lorentz velocity electricMatrix rot;push_cast;field_simp [b0,d]
    unfold resistance;push_cast;ring_nf; simp [Complex.I_sq]
    <;>linear_combination (norm:=ring) (-(b:ℂ)^2*E - (b:ℂ)*n*T*s*Z)*Complex.I_sq
  have balance:(n:ℂ)*E+(T:ℂ)*s*Z+(b:ℂ)*rot (electricMatrix s T n b E Z)=0:=by
    unfold electricMatrix rot;push_cast;field_simp [b0];ring_nf;simp [Complex.I_sq] <;>ring
  refine ⟨i,?_,?_⟩
  · unfold heat velocity thermalMatrix;push_cast;ring
  · intro v;constructor
    · intro H;unfold balanced at H;rw [←i] at balance
      have m:ohm n b E v=ohm n b E (velocity s T n b E Z):=by
        apply mul_left_cancel₀ (mul_ne_zero b0 (neg_ne_zero.mpr Complex.I_ne_zero))
        unfold rot at H balance;linear_combination H-balance
      exact mul_left_cancel₀ (lorentz_inverse bn n).2 (add_left_cancel m)
    · rintro rfl;unfold balanced;rw [i];exact balance

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Membrane
