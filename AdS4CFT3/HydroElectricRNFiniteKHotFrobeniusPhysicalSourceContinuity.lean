import AdS4CFT3.HydroElectricRNFiniteKPolarFullResponse
/-! # Frequency-polynomial original physical source maps
At fixed RN background and spatial wave, each actual
original source invariant and contact term is continuous
in the complex Laplace frequency. -/
noncomputable section
open Real Complex
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar

lemma physical_frequency_cont (F:PhysicalFamily):Continuous (F.w):=by
  unfold PhysicalFamily.w
  exact (continuous_id.const_mul Complex.I).div_const _

lemma physical_metric_source_cont (F:PhysicalFamily) (M:MetricSources):Continuous (F.h M):=by
  have C:Continuous (fun w:ℂ=>invMetric F.a F.q w M):=by unfold invMetric;fun_prop
  exact C.comp (physical_frequency_cont F)

lemma physical_electric_source_cont (F:PhysicalFamily) (A:ElectricSources):
    Continuous (F.z A):=by
  have C:Continuous (fun w:ℂ=>invElectric F.a F.q w A):=by unfold invElectric;fun_prop
  exact C.comp (physical_frequency_cont F)

lemma physical_charge_contact_cont (F:PhysicalFamily) (M:MetricSources):
    Continuous (fun w=>chargeContact F.a F.K F.μ M (F.h M w)):=by
  have C:Continuous (fun h:ℂ=>chargeContact F.a F.K F.μ M h):=by unfold chargeContact;fun_prop
  exact C.comp (physical_metric_source_cont F M)

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
