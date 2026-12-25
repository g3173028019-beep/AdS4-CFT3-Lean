import AdS4CFT3.ThermalHairHomogeneousEinsteinKGPolynomials
import Mathlib.Algebra.DualNumber
import Mathlib.Data.Complex.Basic

/-!
# First-order complex Laplace mode of the actual homogeneous areal equations

Use the exact dual-number algebra for the time-dependent polynomial
Einstein rows. The background lapse is D, blackening F, scalar
gradient p; perturbations are delta F=f, delta D=D rho, delta phi=v.
Every time derivative of a perturbation is multiplied by z, while
the static background time derivatives vanish. The linearized rows
then produce the actual momentum constraint and the lapse-gradient
constraint; z=0 is intentionally not divided out. The angular
Einstein row is also kept, and the KG time and radial density
weights are linearized in the very same areal coordinates.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open DualNumber TrivSqZeroExt

def tangent (x dx:ℂ):DualNumber ℂ:=⟨x,dx⟩

@[simp] theorem tangent_fst (x dx:ℂ):(tangent x dx).fst=x:=rfl
@[simp] theorem tangent_snd (x dx:ℂ):(tangent x dx).snd=dx:=rfl

theorem actual_momentum_mode_tangent (r γ F p z f v u:ℂ):
    (momentumPolynomial (tangent r 0) (tangent γ 0) (tangent F f)
      (tangent 0 (z*f)) (tangent 0 (z*v)) (tangent p u)).snd=
      z*(f+2*γ*r*F*p*v):=by
  have two:(2:DualNumber ℂ).fst=2:=rfl
  simp [momentumPolynomial,DualNumber.snd_mul,TrivSqZeroExt.fst_mul,two]
  ring

theorem actual_nonstatic_momentum_constraint (r γ F p z f v u:ℂ)
    (zn:z≠0):
    (momentumPolynomial (tangent r 0) (tangent γ 0) (tangent F f)
      (tangent 0 (z*f)) (tangent 0 (z*v)) (tangent p u)).snd=0↔
      f= -2*γ*r*F*p*v:=by
  rw [actual_momentum_mode_tangent]
  constructor
  · intro h
    have e: f+2*γ*r*F*p*v=0:=(mul_eq_zero.mp h).resolve_left zn
    linear_combination e
  · intro h
    rw [h]
    ring

/-- Static z=0 has no momentum constraint fixing f in terms of v.
The thermodynamic integration constants cannot be excluded by dividing
this row by frequency. -/
theorem actual_static_momentum_tangent_zero (r γ F p f v u:ℂ):
    (momentumPolynomial (tangent r 0) (tangent γ 0) (tangent F f)
      (tangent 0 0) (tangent 0 0) (tangent p u)).snd=0:=by
  simpa only [zero_mul] using actual_momentum_mode_tangent r γ F p 0 f v u

theorem actual_density_mode_tangent (r γ D F p Dr z f v u ρ ρr:ℂ)
    (bg:Dr=γ*r*D*p^2):
    (densityPolynomial (tangent r 0) (tangent γ 0) (tangent D (D*ρ))
      (tangent F f) (tangent Dr (Dr*ρ+D*ρr)) (tangent 0 (z*v)) (tangent p u)).snd=
      D^2*F^2*(ρr-2*γ*r*p*u):=by
  simp [densityPolynomial,pow_two,DualNumber.snd_mul,TrivSqZeroExt.fst_mul,bg]
  ring

theorem actual_density_mode_constraint (r γ D F p Dr z f v u ρ ρr:ℂ)
    (dn:D≠0) (fn:F≠0) (bg:Dr=γ*r*D*p^2):
    (densityPolynomial (tangent r 0) (tangent γ 0) (tangent D (D*ρ))
      (tangent F f) (tangent Dr (Dr*ρ+D*ρr)) (tangent 0 (z*v)) (tangent p u)).snd=0↔
      ρr=2*γ*r*p*u:=by
  rw [actual_density_mode_tangent r γ D F p Dr z f v u ρ ρr bg]
  constructor
  · intro eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left
      (mul_ne_zero (pow_ne_zero 2 dn) (pow_ne_zero 2 fn)))
  · intro e
    rw [e,sub_self,mul_zero]

theorem actual_angular_mode_tangent (K r D F Dr Fr U γ b f fr v ρ ρr:ℂ):
    (angularPolynomial (tangent K 0) (tangent r 0) (tangent D (D*ρ))
      (tangent F f) (tangent Dr (Dr*ρ+D*ρr)) (tangent Fr fr)
      (tangent U (2*γ*b*v))).snd=
      ρ*angularPolynomial K r D F Dr Fr U-
        (D*(f+r*fr+2*γ*r^2*b*v)+r*f*Dr+r*F*D*ρr):=by
  simp [angularPolynomial,pow_two,DualNumber.snd_mul,TrivSqZeroExt.fst_mul]
  ring

theorem actual_angular_mode_constraint (K r D F Dr Fr U γ b f fr v ρ ρr:ℂ)
    (dn:D≠0) (bg:angularPolynomial K r D F Dr Fr U=0):
    (angularPolynomial (tangent K 0) (tangent r 0) (tangent D (D*ρ))
      (tangent F f) (tangent Dr (Dr*ρ+D*ρr)) (tangent Fr fr)
      (tangent U (2*γ*b*v))).snd=0↔
      f+r*fr+r*f*(Dr/D)+r*F*ρr+2*γ*r^2*b*v=0:=by
  rw [actual_angular_mode_tangent, bg,mul_zero,zero_sub,neg_eq_zero]
  constructor
  · intro E
    field_simp [dn]
    linear_combination E
  · intro E
    field_simp [dn] at E
    linear_combination E

def radialMomentumPolynomial {𝕜:Type*} [CommRing 𝕜] (r D F p:𝕜):𝕜:=r^2*D*F*p

theorem radial_momentum_polynomial_is_KG_density (r D F p:ℝ):
    radialMomentumPolynomial r D F p=radialKGFlux r D F p:=rfl

theorem actual_KG_radial_momentum_mode_tangent (r D F p f ρ u:ℂ):
    (radialMomentumPolynomial (tangent r 0) (tangent D (D*ρ))
      (tangent F f) (tangent p u)).snd=
      r^2*(D*F*u+(D*f+D*F*ρ)*p):=by
  simp [radialMomentumPolynomial,pow_two,DualNumber.snd_mul,TrivSqZeroExt.fst_mul]
  ring

def potentialDensityPolynomial {𝕜:Type*} [CommRing 𝕜] (r D b:𝕜):𝕜:=r^2*D*b

theorem actual_KG_potential_density_mode_tangent (r D b M v ρ:ℂ):
    (potentialDensityPolynomial (tangent r 0) (tangent D (D*ρ))
      (tangent b (M*v))).snd=r^2*D*(b*ρ+M*v):=by
  simp [potentialDensityPolynomial,pow_two,DualNumber.snd_mul,TrivSqZeroExt.fst_mul]
  ring

/-- The exact physical temporal flux is defined by S Q_t=r² phi_t.
The background time flux vanishes, so the first variation cannot
contain any delta-S times background-time-gradient term. -/
theorem actual_KG_temporal_flux_mode_tangent (r S δS z v q:ℂ) (sn:S≠0)
    (H:((tangent S δS)*tangent 0 q-(tangent r 0)^2*tangent 0 (z*v)).snd=0):
    q=r^2*z*v/S ∧ z*q=z^2*r^2/S*v:=by
  have e:S*q-r^2*z*v=0:=by
    simpa [pow_two,mul_assoc,DualNumber.snd_mul,TrivSqZeroExt.fst_mul] using H
  have eq:q=r^2*z*v/S:=by apply (eq_div_iff sn).mpr;linear_combination e
  exact ⟨eq,by rw [eq];ring⟩

#print axioms actual_nonstatic_momentum_constraint
#print axioms actual_density_mode_constraint
#print axioms actual_angular_mode_constraint
#print axioms actual_KG_temporal_flux_mode_tangent
end AdS4CFT3.Scalar.Thermal.Homogeneous
