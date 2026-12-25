import AdS4CFT3.HydroElectricRNDyonicEFBoundarySolution
/-!
# Zero-field boost modulus and the incoherent electric experiment

At B=0 stationarity requires nE+Tsζ=0 and does not fix the horizon
velocity. The common freedom is a genuine normalizable Lorentz boost,
with boundary momentum (ε+p)v. In the momentum-orthogonal experiment
the boost cancels, and the resulting intrinsic conductivity is
(Ts/(ε+p))². This is distinct from assigning a finite clean DC
conductivity for an arbitrary homogeneous electric source.
-/
noncomputable section
set_option maxHeartbeats 370000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.CompactDC
open Flow Stationary Membrane
namespace ZeroField

def work (h n:ℝ):ℝ:=temperature h n 0*entropy h
def enthalpy (h n:ℝ):ℝ:=3*mass h n 0
def noForce (h n:ℝ) (E Z:ℂ):Prop:=(n:ℂ)*E+(work h n:ℂ)*Z=0
def boostMetric (h n:ℝ) (v:ℂ) (u:ℝ):ℂ:=((f h n 0 u:ℂ)-1)*v
def boostPhoton (h n:ℝ) (v:ℂ) (u:ℝ):ℂ:=((chemical h n:ℂ)-(n:ℂ)*u)*v

theorem boost_dictionary {h:ℝ} (hp:0<h) (n:ℝ):
    work h n+chemical h n*n=enthalpy h n ∧ 0<enthalpy h n:=by
  constructor
  · unfold work enthalpy temperature entropy chemical mass;field_simp [hp.ne',Real.pi_ne_zero] <;>ring
  · unfold enthalpy mass;positivity

theorem no_force_iff (h n:ℝ) (E Z v:ℂ):
    balanced (entropy h) (temperature h n 0) n 0 E Z v ↔ noForce h n E Z:=by
  simp [balanced,noForce,work]

theorem obstruction_independent {h n:ℝ} (hp:0<h) (hot:0<temperature h n 0) (E Z v:ℂ):
    HasDerivAt (normalized h n 0 v (ohm n 0 E v) E Z) 0 0 ↔ noForce h n E Z:=
  (true_no_log hp hot E Z v).trans (no_force_iff h n E Z v)

theorem ordinary_boost {h:ℝ} (hp:0<h) (n:ℝ) (v:ℂ):
    boostMetric h n v 0= -v ∧ boostMetric h n v h⁻¹=0 ∧ boostPhoton h n v h⁻¹=0 ∧
    ∀u:ℝ,(f h n 0 u:ℂ)*deriv (boostMetric h n v) u-
      deriv (fun w=>(f h n 0 w:ℂ)) u*boostMetric h n v u=(x h u:ℂ)^2*komar h n 0 v ((n:ℂ)*v) 0 u ∧
      (f h n 0 u:ℂ)*deriv (boostPhoton h n v) u= -((n:ℂ)*v)-(n:ℂ)*boostMetric h n v u:=by
  have h0:=Complex.ofReal_ne_zero.mpr hp.ne'
  obtain ⟨_,_,f0,f1,hT⟩:=endpoint_lapse hp n 0
  refine ⟨by simp [boostMetric,f0],by simp [boostMetric,f1],?_,?_⟩
  · simp [boostPhoton,chemical,div_eq_mul_inv]
  · intro u
    have F:HasDerivAt (f h n 0) (3*mass h n 0*(x h u)^2-n^2*(x h u)^3) u:=by
      rw [funext (fun w=>quartic h n 0 w hp.ne')]
      have D:HasDerivAt (x h) (-1) u:=(hasDerivAt_id' u).const_sub _
      apply ((((D.fun_pow 3).const_mul _).const_sub _).fun_add ((D.fun_pow 4).const_mul _)).congr_deriv
      simp [Qn];ring
    have G:HasDerivAt (fun w:ℝ=>(w:ℂ)) 1 u:=by simpa using (hasDerivAt_id' u).ofReal_comp
    have M:=(F.ofReal_comp.sub_const 1).mul_const v
    have P:=((G.const_mul (n:ℂ)).const_sub (chemical h n:ℂ)).mul_const v
    change HasDerivAt (boostMetric h n v) _ u at M
    change HasDerivAt (boostPhoton h n v) _ u at P
    rw [M.deriv,P.deriv,F.ofReal_comp.deriv];unfold boostMetric komar kinetic drive
    have H:((h:ℂ)^2*(κ h n 0:ℂ))=(work h n:ℂ):=by exact_mod_cast hT
    have W:work h n=3*mass h n 0-chemical h n*n:=by
      have t:work h n+chemical h n*n=3*mass h n 0:=(boost_dictionary hp n).1
      linarith only [t]
    rw [H,W];unfold x chemical;push_cast;constructor <;>field_simp [h0] <;>ring

def incoherentJ (h n:ℝ) (E v:ℂ):ℂ:=
  ((work h n:ℂ)*ohm n 0 E v-(n:ℂ)*heat (entropy h) (temperature h n 0) v)/(enthalpy h n:ℂ)
def incoherentSource (h n:ℝ) (E Z:ℂ):ℂ:=E-(chemical h n:ℂ)*Z

theorem intrinsic_conductivity {h n:ℝ} (hp:0<h) (hot:0<temperature h n 0) (E Z v:ℂ) (H:noForce h n E Z):
    incoherentJ h n E v=((work h n/enthalpy h n:ℝ):ℂ)^2*incoherentSource h n E Z:=by
  have e:=boost_dictionary hp n
  have w:=Complex.ofReal_ne_zero.mpr e.2.ne'
  have k:(enthalpy h n:ℂ)=(work h n:ℂ)+(chemical h n:ℂ)*n:=by exact_mod_cast e.1.symm
  unfold incoherentJ incoherentSource ohm heat lorentz
  rw [show (temperature h n 0:ℂ)*entropy h=(work h n:ℂ) by simp [work]]
  unfold noForce at H;push_cast;field_simp [w]
  rw [k];linear_combination (norm:=ring) (work h n:ℂ)*chemical h n*H

theorem open_zero_field {h n:ℝ} (nn:n≠0) (E Z v:ℂ) (H:noForce h n E Z) (J:ohm n 0 E v=0):
    E= -(work h n/n:ℝ)*Z ∧
    heat (entropy h) (temperature h n 0) v=((work h n/n:ℝ):ℂ)^2*Z:=by
  have N:=Complex.ofReal_ne_zero.mpr nn
  unfold noForce at H;unfold ohm lorentz at J;push_cast at J;unfold heat
  rw [show (temperature h n 0:ℂ)*entropy h=(work h n:ℂ) by simp [work]]
  push_cast;constructor <;>field_simp [N]
  · linear_combination (norm:=ring) H
  · linear_combination (norm:=ring) (work h n:ℂ)*((n:ℂ)*J-H)

end ZeroField
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.CompactDC
