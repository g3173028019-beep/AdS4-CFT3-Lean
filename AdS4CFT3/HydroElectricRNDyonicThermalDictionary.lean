import AdS4CFT3.HydroElectricRNDyonicSchwarzschildPhoton
import AdS4CFT3.HydroElectricRNDyonicDCThermopower
/-!
# Magnetization-subtracted boundary transport on the actual hot RN brane

Computed boundary energy and boundary charge fluxes must first be
combined as P−μJ. The thermal magnetization subtraction carries a
factor two in the thermal-force column. Only after this subtraction
do the electrical and heat matrices equal their regular horizon
values. No finite-frequency retarded response is asserted.
-/
noncomputable section
set_option maxHeartbeats 330000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.CompactDC
open Stationary Membrane Flow DCExperiment
namespace Dictionary

def rawCharge (h n b:ℝ) (v E Z:ℂ):ℂ:=UV.coordinateFlux h n b v (ohm n b E v) E Z h⁻¹
def rawEnergy (h n b:ℝ) (v E Z:ℂ):ℂ:=UV.BY h n b v (ohm n b E v) E Z h⁻¹
def rawHeat (h n b:ℝ) (v E Z:ℂ):ℂ:=rawEnergy h n b v E Z-(chemical h n:ℂ)*rawCharge h n b v E Z
def transportJ (h n b:ℝ) (v E Z:ℂ):ℂ:=rawCharge h n b v E Z+(magnetization h b:ℂ)*rot Z
def transportQ (h n b:ℝ) (v E Z:ℂ):ℂ:=
  rawHeat h n b v E Z+(magnetization h b:ℂ)*rot E+2*(thermalM h n b:ℂ)*rot Z

theorem boundary_split {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) (v E Z:ℂ):
    rawCharge h n b v E Z=ohm n b E v-(magnetization h b:ℂ)*rot Z ∧
    rawHeat h n b v E Z=heat (entropy h) (temperature h n b) v-(magnetization h b:ℂ)*rot E-
      2*(thermalM h n b:ℂ)*rot Z:=by
  have x:=UV.compact_maxwell hp hot v E Z (u:=h⁻¹) ⟨inv_pos.mpr hp,le_rfl⟩
  have k:=((UV.boundary_energy hp hot v (ohm n b E v) E Z).1)
  have τ:(h:ℂ)^2*κ h n b=(temperature h n b:ℂ)*entropy h:=by exact_mod_cast (endpoint_lapse hp n b).2.2.2.2
  have hc:=Complex.ofReal_ne_zero.mpr hp.ne'
  unfold rawHeat rawCharge rawEnergy;rw [x,k]
  constructor
  · unfold EF.current magnetization;push_cast;ring
  · unfold komar kinetic drive EF.current chemical heat magnetization thermalM
    rw [τ];push_cast;field_simp [hc] <;>ring

theorem corrected_membrane {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) (v E Z:ℂ):
    transportJ h n b v E Z=ohm n b E v ∧
    transportQ h n b v E Z=heat (entropy h) (temperature h n b) v:=by
  obtain ⟨J,Q⟩:=boundary_split hp hot v E Z;unfold transportJ transportQ;rw [J,Q];constructor <;>ring

/-- Both rows of the full transport matrix for any direction of E and ζ.
The finite B Hall coefficients exist even when n=0; no momentum
relaxation, auxiliary zero-mode, or measured transport fit enters. -/
theorem physical_transport {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) (bn:b≠0) (E Z:ℂ):
    let s:=entropy h;let T:=temperature h n b;let v:=velocity s T n b E Z
    transportJ h n b v E Z=(n/b:ℝ)*rot E+(s*T/b:ℝ)*rot Z ∧
    transportQ h n b v E Z=(s*T/b:ℝ)*rot E+(T:ℂ)*channel (kLong s T n b) (kHallBar s T n b) Z:=by
  let s:=entropy h;let T:=temperature h n b;let v:=velocity s T n b E Z
  obtain ⟨J,Q⟩:=corrected_membrane hp hot v E Z
  obtain ⟨j,q,_⟩:=unique_horizon_velocity bn s T n E Z
  dsimp only;change transportJ h n b v E Z=_ ∧ transportQ h n b v E Z=_
  rw [J,Q,j,q];constructor
  · unfold electricMatrix;rw [mul_comm T s]
  · rw [←fixed_electric bn];simp [thermalMatrix,rot,mul_comm T s] <;> rfl

theorem measured_open {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) (bn:b≠0) (nn:n≠0) (E Z:ℂ):
    let s:=entropy h;let T:=temperature h n b;let v:=velocity s T n b E Z
    transportJ h n b v E Z=0 →
      E= -(T:ℂ)*seebeck s n*Z ∧
      transportQ h n b v E Z=(T:ℂ)*channel (kLong s T n b) (kHall s T n b) Z:=by
  let s:=entropy h;let T:=temperature h n b;let v:=velocity s T n b E Z
  obtain ⟨J,Q⟩:=corrected_membrane hp hot v E Z
  obtain ⟨j,q,_⟩:=unique_horizon_velocity bn s T n E Z
  dsimp only;intro zero
  have hj:electricMatrix s T n b E Z=0:=j.symm.trans (J.symm.trans zero)
  exact ⟨(open_voltage nn bn s T E Z).mp hj,Q.trans (q.trans (zero_current_heat nn bn s T E Z hj))⟩

theorem boundary_energy_accounting {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) (E Z v:ℂ):
    let j:=ohm n b E v
    Tendsto (fun r=>UV.BY h n b v j E Z (distance h r)) atTop (𝓝 (rawEnergy h n b v E Z)) ∧
    Tendsto (fun r=>EF.current b j Z (distance h r)) atTop (𝓝 (rawCharge h n b v E Z)):=by
  let j:=ohm n b E v
  have d:=(coordinate_ends hp).2.1
  have q:=UV.boundary_energy hp hot v j E Z
  have e:=UV.compact_maxwell hp hot v E Z (u:=h⁻¹) ⟨inv_pos.mpr hp,le_rfl⟩
  have t:ContinuousAt (EF.current b j Z) h⁻¹:=by unfold EF.current;fun_prop
  dsimp only;unfold rawEnergy rawCharge;rw [q.1,e]
  exact ⟨q.2.comp d,t.tendsto.comp d⟩

end Dictionary
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.CompactDC
