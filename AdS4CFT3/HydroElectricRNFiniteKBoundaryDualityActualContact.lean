import AdS4CFT3.HydroElectricRNBoundaryDualityContactGroup
import AdS4CFT3.HydroElectricRNFiniteKExtremalDyonicPhysicalPassivity
/-!
# Physical extremal dyonic strict passivity under boundary local contacts

The verified bulk solution carries the actual normalized UV
current pair. A real Hall contact modifies only that boundary
readout and leaves the true dissipative power invariant.
The oriented graph S/T compositions likewise preserve its
strict passivity; only the real Hodge rotations correspond
to the independently established covariant bulk rotation.
The arbitrary contact word is a boundary graph statement,
not a claim of a new quantum-equivalent bulk theory.
-/
noncomputable section
open Real Complex
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
open Polar Polar.Extremal ExtremalAxial ExtremalLab BoundaryDuality
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

theorem actual_extremal_boundary_contact_passivity (F:ExtremePhysicalFamily) {s:ℂ}
    (S:0≤s.re) (s0:s≠0) {c b:ℝ} (angle:c^2+b^2=1)
    {ex ey:ℂ} (src:ex≠0∨ey≠0) (t:ℝ):
    ∃R:Readout,∃U GYY GYA GAA:ℂ,
      let L:=longitudinalL s R
      let jx:=L/labDen L U c b*ex+labHall L U c b*ey
      let jy:=U/labDen L U c b*ey-labHall L U c b*ex
      ActualScaledDyonicLabProfile F s c b R GYY GYA GAA 0 0 ex ey jx jy∧
      physicalWork ex ey (jx+(t:ℂ)*ey) (jy-(t:ℂ)*ex)=physicalWork ex ey jx jy∧
      0<physicalWork ex ey (jx+(t:ℂ)*ey) (jy-(t:ℂ)*ex):=by
  obtain ⟨R,U,GYY,GYA,GAA,A,P⟩:=actual_extremal_full_dyonic_strict_passivity F S s0 angle src
  let L:=longitudinalL s R
  let jx:=L/labDen L U c b*ex+labHall L U c b*ey
  let jy:=U/labDen L U c b*ey-labHall L U c b*ex
  have E:=work_contact t ⟨ex,ey,jx,jy⟩
  change physicalWork ex ey (jx+(t:ℂ)*ey) (jy-(t:ℂ)*ex)=physicalWork ex ey jx jy at E
  refine ⟨R,U,GYY,GYA,GAA,A,?_⟩
  exact ⟨E,by rw [E];exact P⟩

theorem actual_extremal_boundary_duality_word_passivity (F:ExtremePhysicalFamily) {s:ℂ}
    (S:0≤s.re) (s0:s≠0) {c b:ℝ} (angle:c^2+b^2=1)
    {ex ey:ℂ} (src:ex≠0∨ey≠0) (word:List Bool):
    ∃R:Readout,∃U GYY GYA GAA:ℂ,
      let L:=longitudinalL s R
      let jx:=L/labDen L U c b*ex+labHall L U c b*ey
      let jy:=U/labDen L U c b*ey-labHall L U c b*ex
      ActualScaledDyonicLabProfile F s c b R GYY GYA GAA 0 0 ex ey jx jy∧
      0<BoundaryDuality.work (transformWord word ⟨ex,ey,jx,jy⟩):=by
  obtain ⟨R,U,GYY,GYA,GAA,A,P⟩:=actual_extremal_full_dyonic_strict_passivity F S s0 angle src
  refine ⟨R,U,GYY,GYA,GAA,A,?_⟩
  apply word_strict_passive
  simpa only [BoundaryDuality.work,physicalWork] using P

end AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
