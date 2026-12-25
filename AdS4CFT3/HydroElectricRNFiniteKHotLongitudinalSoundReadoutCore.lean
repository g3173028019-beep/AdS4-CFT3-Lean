import AdS4CFT3.HydroElectricRNDyonicLongitudinalTraces
import AdS4CFT3.HydroElectricRNFiniteKResponseMatrix
/-!
# Correctly scaled hot longitudinal sound trace dictionary

At the sound corner the physical energy and density matrix
has a K⁻¹ enhancement in EJL invariant source coordinates.
The local density metric contact must be kept separate.
Write x=K² P and y=K M. The true four entries then have
precisely the rescaled forms below. This carries the
charged eigenbasis into the physical boundary observables.
-/
noncomputable section
set_option maxHeartbeats 200000
open Real Complex
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium
open Longitudinal

theorem sound_scaled_readouts {a K ν:ℝ} (ha:0≤a) (K0:0<K) (ν0:ν≠0) (P M:ℂ):
    let p:ℂ:=(rootP a K:ℂ)
    let m:ℂ:=(rootM a K:ℂ)
    let d:ℂ:=(delta a K:ℂ)
    let x:ℂ:=(K:ℂ)^2*P
    let y:ℂ:=(K:ℂ)*M
    let R:=Longitudinal.response (a:ℂ) (K:ℂ) (ν:ℂ) p m P M
    (K:ℂ)*R.energyMetric=(p*x-m*(K:ℂ)*y)/(6*d)∧
    (K:ℂ)*R.energyElectric=4*(ν:ℂ)*(x-(K:ℂ)*y)/(3*d)∧
    (K:ℂ)*(R.densityMetric-(a:ℂ)/(2*(ν:ℂ)*(K:ℂ)))=
      -4*(a:ℂ)*((K:ℂ)*y-x)/(8*(ν:ℂ)*d)∧
    (K:ℂ)*R.densityElectric=(p*y-((rootM a K/K:ℝ):ℂ)*x)/d:=by
  have prod:(rootP a K:ℂ)*(rootM a K:ℂ)= -4*(a:ℂ)*(K:ℂ):=by
    exact_mod_cast root_product ha K0.le
  have kn:(K:ℂ)≠0:=ofReal_ne_zero.mpr K0.ne'
  have vn:(ν:ℂ)≠0:=ofReal_ne_zero.mpr ν0
  have dn:(delta a K:ℂ)≠0:=ofReal_ne_zero.mpr (delta_pos ha K0.le).ne'
  have eq:(delta a K:ℂ)=(rootP a K:ℂ)-(rootM a K:ℂ):=by unfold delta;push_cast;rfl
  dsimp only
  unfold Longitudinal.response
  simp only
  rw [←eq,prod]
  push_cast
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  · field_simp [kn,dn] <;>ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
