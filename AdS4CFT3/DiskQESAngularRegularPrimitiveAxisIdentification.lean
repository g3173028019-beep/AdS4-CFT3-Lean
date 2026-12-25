import AdS4CFT3.DiskQESAngularRegularInverseAxisTrace
import AdS4CFT3.DiskQESAngularRegularInverseSlopeModel

/-! # Genuine single-valued axial height for the regular reconstructed disk

The actual angular inverse representative has identically zero trace
at t=1 because its weighted L² physical energy is finite.
The anchored primitive's true angular derivative there equals that
representative. Consequently its physical axial height is independent
of the angle, as required when the angular circle collapses.
No higher smoothness in Cartesian tip coordinates is claimed.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_regular_inverse_primitive_axis_unique {u : DiskEnergyHilbert} {R A : ℝ×ℝ→ℝ}
    (S : RegularInversePhysicalSlopeModel u R A) (φ θ : ℝ):
    anchoredRegularPhysicalPrimitive R 1 φ=anchoredRegularPhysicalPrimitive R 1 θ := by
  have T:(1:ℝ)∈Icc 0 1:=⟨zero_le_one,le_rfl⟩
  have Z:=actual_regular_inverse_angular_axis_zero S.angularSmooth.continuous S.angularPeriodic S.angularRep
  have D:∀η:ℝ,HasDerivAt (anchoredRegularPhysicalPrimitive R 1) 0 η:=fun η=>by
    simpa only [Z η] using regular_inverse_model_primitive_angular S T η
  exact is_const_of_deriv_eq_zero (fun η=>(D η).differentiableAt) (fun η=>(D η).deriv) φ θ

#print axioms actual_regular_inverse_primitive_axis_unique
end AdS4CFT3.DiskQES.Angular
