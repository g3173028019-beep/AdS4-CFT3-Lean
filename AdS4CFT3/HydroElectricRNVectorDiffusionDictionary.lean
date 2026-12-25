import AdS4CFT3.HydroElectricRNVectorBulkTransport
import AdS4CFT3.HydroChargeEinstein
/-!
# Three independent RN probes of the charged first-gradient transport coefficient

At arbitrary signed Q the isobaric source-gradient BVP, the measured RN
thermodynamic tangent and the pole-subtracted homogeneous optical limit
agree. The first is computed with the full vector metric backreaction;
the second differentiates pressure, density and T δ(μ/T); the third
uses nonzero-frequency horizon-regular Maxwell--graviton modes.
-/
noncomputable section
set_option maxHeartbeats 300000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Vector.Physical
open AdS4CFT3.Planar.Hydro.Charge

def tangentSus (q h g:ℝ):ℝ:=
  deriv (fun t=>Thermo.rho (q+t) (Thermo.rPath q h t) g) 0/deriv (Thermo.force q h) 0

theorem geometric_einstein_relation {q h g:ℝ} (hp:0<h) (gn:g≠0) (hot:q^2<3):
    diffusion q h*tangentSus q h g=(DC.h (q^2))^2/g^2 := by
  have s:=Thermo.susceptibility_is_measured (Q:=q) hp gn hot
  unfold tangentSus;rw [s.1,(diffusion_value q hp).1]
  unfold Thermo.susceptibility DC.h
  field_simp [hp.ne',gn,show 1+q^2≠0 by positivity,show 3+q^2≠0 by positivity] <;> ring

/-- The optical residue is fixed, not freely subtracted to obtain a match.
Unlike a division by density, this argument includes Q=0 and Q<0. -/
theorem optical_verification {q h g:ℝ} (hp:0<h) (gn:g≠0) (hot:q^2<3):
    Tendsto (fun ω:ℝ=>DC.optical (sq_nonneg q) hot g ω-
      Complex.I*((2*(q:ℂ))^2/((g:ℂ)^2*DC.enthalpy (q^2)))/ω)
      (𝓝[≠]0) (𝓝 ((diffusion q h*tangentSus q h g:ℝ):ℂ)) := by
  have qn:(2*q)^2=4*q^2:=by ring
  have op:=DC.pole_subtracted (sq_nonneg q) hot (g:=g) qn
  have hw:= (DC.thermodynamics (sq_nonneg q) qn).2.2
  rw [←hw,←geometric_einstein_relation hp gn hot] at op;push_cast at op ⊢;exact op

/-- A unit thermodynamic force produces ∂ₓn=χ. The actual bulk current
in this normalization (g=1) then equals minus the incoherent conductivity,
at every exterior slice, as well as in the coefficient of Aₓ at infinity. -/
theorem covariant_force_readout {q h r:ℝ} (hp:0<h) (hr:h<r) (hot:q^2<3):
    let ν:=tangentSus q h 1;let U:=Equation.background (q^2) h r
    HasDerivAt (fun e=> -Flux.incoming r U (number q h) ν
      (component q h ν r) (deriv (potential q h ν) r) e) (-((DC.h (q^2))^2)) 0 ∧
    Tendsto (fun r:ℝ=>r*potential q h ν r) atTop (𝓝 (-((DC.h (q^2))^2))) := by
  let ν:=tangentSus q h 1
  have E:diffusion q h*ν=(DC.h (q^2))^2:=by
    simpa [ν] using geometric_einstein_relation (q:=q) (g:=1) hp one_ne_zero hot
  have s: -(diffusion q h)*ν= -((DC.h (q^2))^2):=by rw [neg_mul,E]
  dsimp only
  exact ⟨(solved_stationary_vector hot hp hr ν).2.congr_deriv s,
    s ▸ (normalizable_response hp hot ν).2.2⟩

theorem self_dual_neutral {h g:ℝ} (hp:0<h) (gn:g≠0):
    diffusion 0 h=1/h ∧ diffusion 0 h*tangentSus 0 h g=1/g^2 := by
  constructor
  · rw [(diffusion_value 0 hp).1];norm_num;ring
  · simpa [DC.h] using geometric_einstein_relation (q:=0) hp gn (by norm_num)

end AdS4CFT3.Planar.Hydro.FluidGravity.Vector.Physical
