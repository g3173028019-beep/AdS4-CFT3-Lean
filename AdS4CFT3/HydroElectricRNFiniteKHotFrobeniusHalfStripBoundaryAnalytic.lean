import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusHalfStripFullDriven
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusFourierBoundaryAnalytic
/-! The seven original covariant physical boundary readouts are analytic at every actual incoming chart frequency and agree with the original causal physical response. -/
noncomputable section
set_option maxHeartbeats 165000
open Real Complex Set Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar HotDarboux
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

theorem incoming_normal_densities_analytic (F:PhysicalFamily) (C:TwoPolarCharts F.a F.K F.apos.le F.hot) {s:ℂ}
    (P:s∈C.incomingDomain) (M:MetricSources) (A:ElectricSources):
    AnalyticAt ℂ (fun z=>(twoChartNormalCurve F C M A z).tt) s∧
      AnalyticAt ℂ (fun z=>(twoChartNormalCurve F C M A z).a_t) s:=by
  obtain ⟨E0,E1,J0,J1⟩:=C.incoming_density_analytic P F.μ
  have H:=physical_h_analytic F M s
  have Z:=physical_z_analytic F A s
  let R:=C.densities F.μ
  have E:AnalyticAt ℂ (fun z=>(R z).energy (F.h M z) (F.z A z)) s:=(E0.mul H).add (E1.mul Z)
  have J:AnalyticAt ℂ (fun z=>(R z).charge (F.h M z) (F.z A z)) s:=(J0.mul H).add (J1.mul Z)
  have C:AnalyticAt ℂ (fun z=>chargeContact F.a F.K F.μ M (F.h M z)) s:=by
    unfold chargeContact
    exact ((analyticAt_const.mul H).add analyticAt_const).sub analyticAt_const
  exact ⟨E.add analyticAt_const,J.add C⟩

theorem incoming_all_boundary_analytic (F:PhysicalFamily) (C:TwoPolarCharts F.a F.K F.apos.le F.hot) {s:ℂ}
    (P:s∈C.incomingDomain)
    (cT cJ:ℂ) (M:MetricSources) (A:ElectricSources) (i:PhysicalBoundaryIndex):
    AnalyticAt ℂ (twoChartBoundaryCurve F C cT cJ M A i) s:=by
  obtain ⟨E,J⟩:=incoming_normal_densities_analytic F C P M A
  exact raw_ward_boundary_analytic (physical_frequency_analytic F s) E J M A i

theorem incoming_boundary_causal (F:PhysicalFamily) (C:TwoPolarCharts F.a F.K F.apos.le F.hot) {s:ℂ}
    (P:s∈C.incomingDomain) (S:s∈closedRight)
    (cT cJ:ℂ) (M:MetricSources) (A:ElectricSources) (i:PhysicalBoundaryIndex):
    twoChartBoundaryCurve F C cT cJ M A i s=F.actualBoundary S cT cJ M A i:=by
  unfold twoChartBoundaryCurve twoChartRawNormalCurve PhysicalFamily.actualBoundary PhysicalFamily.rawNormal
  dsimp only
  rw [actual_incoming_normal_causal F C P S M A]

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
