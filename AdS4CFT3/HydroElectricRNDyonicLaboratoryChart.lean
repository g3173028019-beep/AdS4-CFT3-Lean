import AdS4CFT3.HydroElectricRNDyonicGenericAngle
import AdS4CFT3.HydroElectricRNDyonicWardContact
/-! ## Exact laboratory identification after the Maxwell Ward contact -/
noncomputable section
open Complex
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal
namespace Orientation
open MagneticCrossing Collision
/-- The charge-angle projective coordinates are b=cos²θ, m=sin²θ.
This spelling restores the two actual divisor components from the
zero-electromagnetic-source calculation. -/
theorem matches_lab (g:Chart) (p:Plane) (c s:ℂ):
    g.dyonic (c^2) (s^2) p=Ward.divisors (g.x p) (g.K p) g.C 1 (g.UX p) c s:=by
  apply Prod.ext <;> dsimp [Chart.dyonic,Chart.base,Ward.divisors] <;> ring

end Orientation
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal
