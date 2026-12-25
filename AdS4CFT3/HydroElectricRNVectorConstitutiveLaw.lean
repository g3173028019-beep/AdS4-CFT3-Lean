import AdS4CFT3.HydroElectricRNVectorForcedSolution
/-!
# First-gradient forced current in the RN/CFT3 Landau representative

No electric, density or pressure source is set to zero. The normal
Einstein equation gives the ideal force law. After using it, the true
Maxwell flux is exactly the familiar σ_Q(E−T∂ₓ(μ/T)), with σ_Q fixed
independently by the optical Kubo solution.
-/
noncomputable section
set_option maxHeartbeats 325000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Vector.Driven
open Physical

def fluidAcceleration (q h p E:ℝ):ℝ:=(number q h*E-p)/(3*m0 q h)
def measuredThermal (q h p ν:ℝ):ℝ:=deriv (thermalPath q h (qSlope q h p ν) (hSlope q h p ν)) 0

theorem ideal_force_iff {q h:ℝ} (hp:0<h) (p A E:ℝ):
    3*m0 q h*A+p-number q h*E=0 ↔ A=fluidAcceleration q h p E := by
  have m:0<m0 q h:=by unfold m0;positivity
  unfold fluidAcceleration;rw [eq_div_iff (by positivity :3*m0 q h≠0)];constructor <;>intro u <;>linarith only [u]

theorem true_constitutive_law {q h:ℝ} (hp:0<h) (hot:q^2<3) (p ν E:ℝ):
    E-diffusion q h*drive q h ν (fluidAcceleration q h p E)=
      (DC.h (q^2))^2*(E-measuredThermal q h p ν) := by
  let n:=number q h;let m:=m0 q h;let D:=diffusion q h;let χ:=tangentSus q h 1
  have mn:m≠0:=by unfold m m0;positivity
  have s:D*χ=(DC.h (q^2))^2:=by simpa [D,χ] using geometric_einstein_relation (g:=1) hp one_ne_zero hot
  have F:ν-2*n*p/(3*m)=χ*measuredThermal q h p ν:=measured_force_decomposition hot hp p ν
  have C:1-2*n^2*D/(3*m)=(DC.h (q^2))^2:=electric_identity hp
  change E-D*(ν+2*n*((n*E-p)/(3*m)))=_
  calc _=(1-2*n^2*D/(3*m))*E-D*(ν-2*n*p/(3*m)):=by field_simp [mn] <;>ring
       _=(DC.h (q^2))^2*E-(D*χ)*measuredThermal q h p ν:=by rw [C,F];ring
       _=_:=by rw [s];ring

/-- One theorem gives both independent vector Einstein equations and the
measured forced boundary constitutive law, at arbitrary physical cutoff. -/
theorem sourced_vector_dictionary {q h r:ℝ} (hot:q^2<3) (hp:0<h) (hr:h<r) (p ν E:ℝ):
    let A:=fluidAcceleration q h p E;let U:=equilibrium q h;let n:=number q h
    let H:=metric q h ν A;let V:=gauge q h ν A
    let F:=projection r (U r) (deriv U r) (deriv (deriv U) r) n p ν A E
      (H r) (deriv H r) (deriv (deriv H) r) (deriv V r)
    HasDerivAt (fun e=>F 1 e+F 0 e/U r) 0 0 ∧ HasDerivAt (F 0) 0 0 ∧
    HasDerivAt (fun e=> -Flux.incoming r (U r) n (ν+n*A-r*E) (H r) (deriv V r) e)
      ((DC.h (q^2))^2*(E-measuredThermal q h p ν)) 0:=by
  dsimp only
  let A:=fluidAcceleration q h p E
  have Eul:= (ideal_force_iff hp p A E).mpr rfl
  have Z:=general_einstein hot hp hr p ν A E
  refine ⟨Z.1,?_,(surface_current hot hp hr ν A E).congr_deriv (true_constitutive_law hp hot p ν E)⟩
  apply Z.2.congr_deriv;rw [Eul];ring

/-- At the AdS boundary the explicit applied electric term remains after
separating the normalizable gauge coefficient in ingoing coordinates.
Equating the latter alone with the total current misses the source term. -/
theorem boundary_forced_current {q h:ℝ} (hot:q^2<3) (hp:0<h) (p ν E:ℝ):
    let A:=fluidAcceleration q h p E
    Tendsto (fun r=>E+r*gauge q h ν A r) atTop
      (𝓝 ((DC.h (q^2))^2*(E-measuredThermal q h p ν))) := by
  dsimp only;let A:=fluidAcceleration q h p E
  have D:=(normalizable_response hp hot (drive q h ν A)).2.2
  have lim:E+(-(diffusion q h)*drive q h ν A)=(DC.h (q^2))^2*(E-measuredThermal q h p ν):=by
    rw [←true_constitutive_law hp hot];unfold A;ring
  rw [←lim];exact D.const_add E

end AdS4CFT3.Planar.Hydro.FluidGravity.Vector.Driven
