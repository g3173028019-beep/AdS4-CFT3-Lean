import AdS4CFT3.ThermalHairJacobiOnShell
import AdS4CFT3.ThermalHairHomogeneousActualStaticCharge

/-!
# Exact legacy real mass/Jacobi equations versus the actual complex areal static master

The original nonlinear BF family theorem is in real
mass/lapse variables (m,χ,w), with D=e^(−χ), F the
blackening, momentum D r²F φ′ and conserved J.
The current independent static EKG analysis uses
S=DF, p=φ′, f=−2δm/r, ρ=−δχ and v=w (complexified).
This module proves the precise algebraic and genuine
derivative transport, including the backreaction and
the charge forcing. It does not import the nonlinear
thermodynamic chart or assume the old and new
Jacobi operators are equal without proof.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open scoped Topology

theorem legacy_real_radial_momentum_match
    {D F w:ℝ→ℝ} {r:ℝ} (W:DifferentiableAt ℝ w r):
    ((qBFRadialMomentum D F w r:ℝ):ℂ)=
      scalarMomentum (fun t:ℝ=>((D t*F t:ℝ):ℂ))
        (deriv (fun t:ℝ=>(w t:ℂ))) r:=by
  unfold qBFRadialMomentum scalarMomentum
  rw [W.hasDerivAt.ofReal_comp.deriv]
  push_cast
  ring

theorem legacy_real_backreaction_weight_match
    (γ:ℝ) (D F φ:ℝ→ℝ):
    (fun r:ℝ=>(qBFBackreactionWeight γ D F φ r:ℂ))=
      (fun r=>2*(γ:ℂ)*backreaction (fun t:ℝ=>((D t*F t:ℝ):ℂ))
        (fun t:ℝ=>((deriv φ t:ℝ):ℂ)) r):=by
  funext r
  unfold qBFBackreactionWeight qBFRadialMomentum backreaction
  push_cast
  ring

theorem legacy_real_backreaction_derivative_match
    {R γ:ℝ} {D F φ v1:ℝ→ℝ} (G:QBFJacobiBackground R γ D F φ v1)
    {r:ℝ} (hr:R<r):
    ((deriv (qBFBackreactionWeight γ D F φ) r:ℝ):ℂ)=
      2*(γ:ℂ)*deriv (backreaction (fun t:ℝ=>((D t*F t:ℝ):ℂ))
        (fun t:ℝ=>((deriv φ t:ℝ):ℂ))) r:=by
  have E:=(G.weight_diff hr).hasDerivAt.ofReal_comp.deriv
  rw [legacy_real_backreaction_weight_match,deriv_const_mul_field] at E
  exact E.symm

theorem legacy_real_hair_slope_derivative_match
    {R γ:ℝ} {D F φ v1:ℝ→ℝ} (G:QBFJacobiBackground R γ D F φ v1)
    {r:ℝ} (hr:R<r):
    ((deriv (qBFHairSlope φ) r:ℝ):ℂ)=
      deriv (staticArealHairSlope (fun t:ℝ=>((deriv φ t:ℝ):ℂ))) r:=by
  have E:=(G.slope_diff hr).hasDerivAt.ofReal_comp.deriv
  have eq:(fun t:ℝ=>(qBFHairSlope φ t:ℂ))=staticArealHairSlope (fun t:ℝ=>((deriv φ t:ℝ):ℂ)):=by
    funext t
    unfold qBFHairSlope staticArealHairSlope
    push_cast <;> rfl
  rw [eq] at E
  exact E.symm

theorem legacy_real_forced_Jacobi_load_match
    {R γ J:ℝ} {D F φ v1 v2 w:ℝ→ℝ} (G:QBFJacobiBackground R γ D F φ v1)
    {r:ℝ} (hr:R<r):
    ((qBFJacobiLoad γ J D F φ v2 w r:ℝ):ℂ)=
      masterLoad γ 0 (fun t:ℝ=>(D t:ℂ)) (fun t:ℝ=>((D t*F t:ℝ):ℂ))
        (fun t:ℝ=>((deriv φ t:ℝ):ℂ)) (fun t:ℝ=>(v2 t:ℂ)) (fun t:ℝ=>(w t:ℂ)) r+
      2*(J:ℂ)*deriv (staticArealHairSlope (fun t:ℝ=>((deriv φ t:ℝ):ℂ))) r:=by
  unfold qBFJacobiLoad qBFJacobiPotential masterLoad
  push_cast
  rw [legacy_real_backreaction_derivative_match G hr,legacy_real_hair_slope_derivative_match G hr]
  push_cast
  simp only [zero_pow (by norm_num:2≠0),zero_mul,zero_div,zero_add]
  ring

theorem legacy_real_loaded_mode_to_static_master
    {R γ J:ℝ} {D F φ v1 v2 w:ℝ→ℝ} (G:QBFJacobiBackground R γ D F φ v1)
    (H:QBFLoadedMode R D F (qBFJacobiLoad γ J D F φ v2 w) w):
    staticArealForcedMaster R γ J
      (fun t:ℝ=>(D t:ℂ)) (fun t:ℝ=>((D t*F t:ℝ):ℂ)) (fun t:ℝ=>((deriv φ t:ℝ):ℂ))
      (fun t:ℝ=>(v2 t:ℂ)) (fun t:ℝ=>(w t:ℂ)) (deriv (fun t:ℝ=>(w t:ℂ))) :=by
  intro r hr
  have eq:scalarMomentum (fun t:ℝ=>((D t*F t:ℝ):ℂ)) (deriv (fun t:ℝ=>(w t:ℂ)))
      =ᶠ[𝓝 r] (fun t:ℝ=>(qBFRadialMomentum D F w t:ℂ)):=by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact (legacy_real_radial_momentum_match (H.scalar x hx)).symm
  exact ((H.equation r hr).ofReal_comp.congr_of_eventuallyEq eq).congr_deriv
    (legacy_real_forced_Jacobi_load_match G hr)

theorem legacy_real_mass_charge_match {r γ:ℝ} (rn:r≠0) (D F φ m w:ℝ→ℝ):
    ((qBFJacobiCurrent γ D F φ m w r:ℝ):ℂ)=
      staticArealCharge γ (fun t:ℝ=>(D t:ℂ)) (fun t:ℝ=>((D t*F t:ℝ):ℂ))
        (fun t:ℝ=>((deriv φ t:ℝ):ℂ)) (fun t:ℝ=> -2*(m t:ℂ)/(t:ℂ)) (fun t:ℝ=>(w t:ℂ)) r:=by
  unfold qBFJacobiCurrent staticArealCharge qBFRadialMomentum backgroundMomentum
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr rn] <;> ring

#print axioms legacy_real_loaded_mode_to_static_master
#print axioms legacy_real_mass_charge_match
end AdS4CFT3.Scalar.Thermal.Homogeneous
