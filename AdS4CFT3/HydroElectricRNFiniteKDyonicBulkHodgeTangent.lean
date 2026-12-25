import AdS4CFT3.HydroElectricRNFiniteKDyonicBulkChargeDensityMetric
/-!
# True electric/magnetic Hodge compatibility including the metric variation

The explicit inverse and volume tangents of the same regular
EF metric give the genuine raised density variation.
Both background charge components and the six independent
field components rotate as the same metric-dependent Hodge
pair, including at the degenerate blackening value f=0.
-/
noncomputable section
set_option maxHeartbeats 400000
open BigOperators
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
open AdS4CFT3.Planar.Dyon
open Polar.ComponentCompat

def actualDensityTangent (f q b:ℂ) (h:EFMetricTangent) (dF:Two):Two:=
  lin 1 1 (raise f 0 0 dF) (densityMetricTwo f h (chargeTwo q b))

lemma zero_metric_charge (f:ℂ) (h:EFMetricTangent):
    electricMetricDensity f 0 h=⟨0,0,0,0,0,0⟩∧magneticMetricDensity f 0 h=⟨0,0,0,0,0,0⟩:=by
  simp [electricMetricDensity,magneticMetricDensity]

lemma charge_background_rotate (f q c b:ℂ):
    rotate c b (metricPair f 0 0 (chargeTwo q 0))=metricPair f 0 0 (chargeTwo (c*q) (b*q)):=by
  rw [metric_compatible]
  apply congrArg (metricPair f 0 0)
  simp only [Hodge_coeffs,chargeTwo,swap,lin]
  simp only [Two.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> first | rfl | ring

theorem actual_density_tangent_rotate (f a c b:ℂ) (h:EFMetricTangent) (dF:Two):
    let dJ:=actualDensityTangent f a 0 h dF
    let P:=rotate c b ⟨dF,dJ⟩
    P.J=actualDensityTangent f (c*a) (b*a) h P.F:=by
  dsimp [actualDensityTangent,rotate]
  rw [actual_charge_density_metric,actual_charge_density_metric]
  simp only [Hodge_coeffs,lin,swap,electricMetricDensity,magneticMetricDensity]
  simp only [Two.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> first | rfl | ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
