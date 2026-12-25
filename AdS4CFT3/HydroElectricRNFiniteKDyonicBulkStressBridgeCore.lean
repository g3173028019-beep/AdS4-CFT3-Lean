import AdS4CFT3.HydroElectricRNFiniteKDyonicBulkStressTangent
/-!
# Actual covariant Maxwell stress and the density variation

The four-dimensional Maxwell density is conformally
invariant. The project Einstein kernel uses the true
covariant stress and both varied inverse-metric factors.
The following direct coefficient comparison identifies
that stress with the mixed density Hodge tangent, for
arbitrary electric/magnetic background charges, all ten
metric tangent components, and all six two-form tangent
components. It keeps the trace and volume variations.
-/
noncomputable section
set_option maxHeartbeats 700000
open BigOperators
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
open AdS4CFT3.Planar.Dyon
open Polar.ComponentCompat Polar.EFCovariant

def actualBackgroundPair (f q b:ℂ):Pair:=metricPair f 0 0 (chargeTwo q b)
def actualFieldTangentPair (f q b:ℂ) (h:EFMetricTangent) (F:Two):Pair:=
  ⟨F,actualDensityTangent f q b h F⟩

def actualCovariantDensityBridge (f q b:ℂ) (h:EFMetricTangent) (F:Two) (i j:Fin 4):Prop:=
  stressVar (actualBarredStressJet f) (actualBarredTangentJet h)
      (AdS4CFT3.Planar.Dyon.entry (chargeTwo q b)) (AdS4CFT3.Planar.Dyon.entry F) i j=
    covariantDensityTangent f h (actualBackgroundPair f q b) (actualFieldTangentPair f q b h F) i j

end AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
