import AdS4CFT3.ThermalHairHomogeneousEFArealEinsteinKG
import AdS4CFT3.ThermalHairHomogeneousExactModeLinearization

/-!
# Actual EF time-dependent Einstein–KG linearization at fixed areal radius

Use a mode exp(z v_EF) with regular advanced scalar amplitude h,
areal blackening amplitude f and relative lapse amplitude rho.
The true advanced mixed Einstein row fixes f=-2 gamma r F p h
for every z!=0, and the radial-null row fixes
rho'=2 gamma r p h'. The angular tangent is the same exact
four-dimensional angular equation. The actual EF KG density
variation contains the extra radial term z r² h and temporal
term z r² h', so no singular 1/F temporal density is used at
the horizon. This produces the true original advanced Jost
equation rather than declaring its relation to a diagonal
static coordinate scalar without reconstructing the EF metric.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Complex

theorem actual_EF_momentum_mode_tangent (r γ D F p z f h u ρ:ℂ):
    (efMomentumPolynomial (tangent r 0) (tangent γ 0) (tangent D (D*ρ))
      (tangent F f) (tangent 0 (z*f)) (tangent 0 (z*h)) (tangent p u)).snd=
    D*z*(f+2*γ*r*F*p*h):=by
  simp [efMomentumPolynomial,DualNumber.snd_mul,TrivSqZeroExt.fst_mul]
  rw [show (2:DualNumber ℂ).fst=2 by rfl]
  ring

theorem actual_EF_nonstatic_momentum_constraint (r γ D F p z f h u ρ:ℂ)
    (dn:D≠0) (zn:z≠0):
    (efMomentumPolynomial (tangent r 0) (tangent γ 0) (tangent D (D*ρ))
      (tangent F f) (tangent 0 (z*f)) (tangent 0 (z*h)) (tangent p u)).snd=0
      ↔f= -2*γ*r*F*p*h:=by
  rw [actual_EF_momentum_mode_tangent]
  constructor
  · intro E
    have eq: f+2*γ*r*F*p*h=0:=(mul_eq_zero.mp E).resolve_left (mul_ne_zero dn zn)
    linear_combination eq
  · intro e
    rw [e]
    ring

theorem actual_EF_density_mode_tangent (r γ D Dr p u ρ ρr:ℂ):
    (efDensityPolynomial (tangent r 0) (tangent γ 0)
      (tangent D (D*ρ)) (tangent Dr (Dr*ρ+D*ρr)) (tangent p u)).snd=
      ρ*efDensityPolynomial r γ D Dr p+D*(ρr-2*γ*r*p*u):=by
  simp [efDensityPolynomial,pow_two,DualNumber.snd_mul,TrivSqZeroExt.fst_mul]
  ring

theorem actual_EF_density_mode_constraint (r γ D Dr p u ρ ρr:ℂ)
    (dn:D≠0) (B:efDensityPolynomial r γ D Dr p=0):
    (efDensityPolynomial (tangent r 0) (tangent γ 0)
      (tangent D (D*ρ)) (tangent Dr (Dr*ρ+D*ρr)) (tangent p u)).snd=0
      ↔ρr=2*γ*r*p*u:=by
  rw [actual_EF_density_mode_tangent,B,mul_zero,zero_add]
  constructor
  · intro e
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left dn)
  · intro e
    rw [e,sub_self,mul_zero]

theorem actual_EF_KG_temporal_density_tangent (r p h u:ℂ):
    (efTemporalKGFlux (tangent r 0) (tangent p u)).snd=r^2*u:=by
  simp [efTemporalKGFlux,pow_two,DualNumber.snd_mul,TrivSqZeroExt.fst_mul]

theorem actual_EF_KG_radial_density_tangent (r D F p f h u ρ z:ℂ):
    (efRadialKGFlux (tangent r 0) (tangent D (D*ρ)) (tangent F f)
      (tangent 0 (z*h)) (tangent p u)).snd=
      r^2*(z*h+D*F*u+(D*f+D*F*ρ)*p):=by
  simp [efRadialKGFlux,pow_two,DualNumber.snd_mul,TrivSqZeroExt.fst_mul]
  ring <;> simp

#print axioms actual_EF_nonstatic_momentum_constraint
#print axioms actual_EF_density_mode_constraint
#print axioms actual_EF_KG_radial_density_tangent
end AdS4CFT3.Scalar.Thermal.Homogeneous
