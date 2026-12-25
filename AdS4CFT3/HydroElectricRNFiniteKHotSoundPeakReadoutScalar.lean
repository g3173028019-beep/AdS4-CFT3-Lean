import AdS4CFT3.HydroElectricRNDyonicLongitudinalTraces
/-! Exact electric density-row rescaling at the sound resonance. -/
noncomputable section
open Real Complex
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal
theorem sound_peak_electric_scalar {ε p m x y a ν:ℂ}
    (p0:p≠0) (gap0:p-m≠0) (prod:p*m= -4*a*ε^2):
    ε^3*(response a (ε^2) ν p m x y).densityElectric=
      (p*(ε*(ε^2*y))+(4*a/p)*(ε^5*x))/(p-m) :=by
  unfold response
  field_simp [p0,gap0]
  linear_combination (norm:=ring) -ε^3*x*prod


end AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
