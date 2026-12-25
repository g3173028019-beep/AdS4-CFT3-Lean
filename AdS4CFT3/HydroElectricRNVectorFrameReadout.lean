import AdS4CFT3.HydroElectricRNVectorLandauMomentum
import AdS4CFT3.HydroElectricRNVectorIntrinsicMomentum
import AdS4CFT3.HydroElectricRNVectorConstitutiveLaw
import AdS4CFT3.HydroElectricRNBoostedBrownYork
/-!
# Complete mixed Brown--York Landau readout of the forced RN vector

The extrinsic term, intrinsic Einstein counterterm, and any independent
normalizable boost are kept separate. The regular solution's total
boundary Tᵗₓ vanishes. Adding a constant infinitesimal frame boost changes
this limit by (ε+p)δuˣ=3m δuˣ, so the Landau prescription fixes it uniquely.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Vector.Driven.Momentum
open Physical

def renormalized (q h p ν A r:ℝ):ℝ:=
  let U:=equilibrium q h r;let H:=metric q h ν A r
  reading q h p ν A r+2*r^3*deriv (fun e:ℝ=>
    Intrinsic.mixed r U (e*H) (e*slope r (number q h) p ν) (e*((U-r^2)*A))) 0

theorem no_counterterm_momentum {q h r:ℝ} (hot:q^2<3) (hp:0<h) (hr:h<r) (p ν A:ℝ):
    renormalized q h p ν A r=reading q h p ν A r:=by
  have rp:=hp.trans hr
  have up:0<equilibrium q h r:=by rw [lapse_match rp];exact Equation.exterior_positive hot hp hr
  have z:HasDerivAt (fun e:ℝ=>Intrinsic.mixed r (equilibrium q h r) (e*metric q h ν A r)
    (e*slope r (number q h) p ν) (e*((equilibrium q h r-r^2)*A))) 0 0:=by
    apply (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    filter_upwards with e;exact Intrinsic.exact_zero rp up _ _ _
  unfold renormalized;dsimp only;rw [z.deriv];ring

theorem landau_frame {q h:ℝ} (hot:q^2<3) (hp:0<h) (p ν A:ℝ):
    Tendsto (renormalized q h p ν A) atTop (𝓝 0):=by
  apply (cutoff_potential_limit hot hp p ν A).congr'
  filter_upwards [eventually_gt_atTop h] with r hr;exact (no_counterterm_momentum hot hp hr p ν A).symm

theorem boost_momentum (m v:ℝ):
    deriv (Constraint.Dictionary.localStress m 0 v 0 0 1) 0=3*m*v:=by
  rw [(Constraint.Dictionary.stress_derivative ..).deriv]
  norm_num [Constraint.Dictionary.idealTangent,Constraint.Dictionary.rest,Constraint.Dictionary.localRate] <;> ring

theorem unique_landau_boost {q h v:ℝ} (hot:q^2<3) (hp:0<h) (p ν A:ℝ):
    Tendsto (fun r=>renormalized q h p ν A r+
      deriv (Constraint.Dictionary.localStress (m0 q h) 0 v 0 0 1) 0) atTop (𝓝 0) ↔ v=0:=by
  rw [boost_momentum];have l:= (landau_frame hot hp p ν A).add_const (3*m0 q h*v)
  simp only [zero_add] at l
  constructor
  · intro L;have z:=tendsto_nhds_unique l L
    exact (mul_eq_zero.mp z).resolve_left (by unfold m0;positivity)
  · rintro rfl;simpa using landau_frame hot hp p ν A

theorem current_in_measured_frame {q h:ℝ} (hot:q^2<3) (hp:0<h) (p ν E:ℝ):
    let A:=fluidAcceleration q h p E
    Tendsto (renormalized q h p ν A) atTop (𝓝 0) ∧
    Tendsto (fun r=>E+r*gauge q h ν A r) atTop
      (𝓝 ((DC.h (q^2))^2*(E-measuredThermal q h p ν))) :=
  ⟨landau_frame hot hp p ν _,boundary_forced_current hot hp p ν E⟩

end AdS4CFT3.Planar.Hydro.FluidGravity.Vector.Driven.Momentum
