import AdS4CFT3.HydroElectricRNFiniteKDyonicBulkMetricTangentCore
/-!
# Sparse direct charged-background Maxwell density metric coefficients

The base field has only its independent electric and magnetic
slots. First contract those sparse fields with the inverse
matrix tangent, then substitute the ten explicit inverse
components and the determinant tangent.
-/
noncomputable section
set_option maxHeartbeats 300000
open BigOperators
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
open AdS4CFT3.Planar.Dyon
open Polar.ComponentCompat

theorem actual_charge_density_metric (f q b:ℂ) (h:EFMetricTangent):
    densityMetricTwo f h (chargeTwo q b)=
      lin 1 1 (electricMetricDensity f q h) (magneticMetricDensity f b h) :=by
  unfold densityMetricTwo electricMetricDensity magneticMetricDensity lin
  simp only [Two.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    simp [densityMetricSlot,efMatMul,barredEFInverse,chargeTwo,
      AdS4CFT3.Planar.Dyon.entry,Fin.sum_univ_four]
    simp [tangent_inverse_exact,tangentInverseComponents,EFMetricTangent.entry,
      tangent_volume_exact,chargeMetricFactor]
    ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
