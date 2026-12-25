import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusFourierFullDriven
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusFixedKBoundaryAnalytic
/-!
# Actual full seven covariant CFT response on nonstatic Fourier neighborhoods
The two genuine frequency charts provide the actual source
normalized polar density responses and full original EF fields.
All six metric/gauge source maps, local contacts and all seven
original physical stress/current boundary readouts are analytic
and match the actual causal dictionary where overlapping.
-/
noncomputable section
set_option maxHeartbeats 165000
open Real Complex Set Metric
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

def twoChartRawNormalCurve (F:PhysicalFamily) (C:TwoPolarCharts F.a F.K F.apos.le F.hot) (M:MetricSources) (A:ElectricSources) (s:ℂ):NormalCoefficients:=
  let P:=twoChartNormalCurve F C M A s
  rawWardReadout F.a F.μ F.q (F.w s) M A P.tt P.a_t
def twoChartBoundaryCurve (F:PhysicalFamily) (C:TwoPolarCharts F.a F.K F.apos.le F.hot) (cT cJ:ℂ) (M:MetricSources) (A:ElectricSources)
    (i:PhysicalBoundaryIndex) (s:ℂ):ℂ:=
  boundaryVariation F.a F.μ cT cJ M (twoChartRawNormalCurve F C M A s) i

theorem two_chart_normal_densities_analytic (F:PhysicalFamily) (C:TwoPolarCharts F.a F.K F.apos.le F.hot) {s:ℂ}
    (P:s∈C.domain) (M:MetricSources) (A:ElectricSources):
    AnalyticAt ℂ (fun z=>(twoChartNormalCurve F C M A z).tt) s∧
      AnalyticAt ℂ (fun z=>(twoChartNormalCurve F C M A z).a_t) s:=by
  obtain ⟨E0,E1,J0,J1⟩:=C.density_analytic P F.μ
  have H:=physical_h_analytic F M s
  have Z:=physical_z_analytic F A s
  let R:=C.densities F.μ
  have E:AnalyticAt ℂ (fun z=>(R z).energy (F.h M z) (F.z A z)) s:=(E0.mul H).add (E1.mul Z)
  have J:AnalyticAt ℂ (fun z=>(R z).charge (F.h M z) (F.z A z)) s:=(J0.mul H).add (J1.mul Z)
  have C:AnalyticAt ℂ (fun z=>chargeContact F.a F.K F.μ M (F.h M z)) s:=by
    unfold chargeContact
    exact ((analyticAt_const.mul H).add analyticAt_const).sub analyticAt_const
  exact ⟨E.add analyticAt_const,J.add C⟩

theorem two_chart_all_boundary_analytic (F:PhysicalFamily) (C:TwoPolarCharts F.a F.K F.apos.le F.hot) {s:ℂ}
    (P:s∈C.domain)
    (cT cJ:ℂ) (M:MetricSources) (A:ElectricSources) (i:PhysicalBoundaryIndex):
    AnalyticAt ℂ (twoChartBoundaryCurve F C cT cJ M A i) s:=by
  obtain ⟨E,J⟩:=two_chart_normal_densities_analytic F C P M A
  exact raw_ward_boundary_analytic (physical_frequency_analytic F s) E J M A i

theorem two_chart_boundary_causal (F:PhysicalFamily) (C:TwoPolarCharts F.a F.K F.apos.le F.hot) {s:ℂ}
    (P:s∈C.domain) (S:s∈closedRight)
    (cT cJ:ℂ) (M:MetricSources) (A:ElectricSources) (i:PhysicalBoundaryIndex):
    twoChartBoundaryCurve F C cT cJ M A i s=F.actualBoundary S cT cJ M A i:=by
  unfold twoChartBoundaryCurve twoChartRawNormalCurve PhysicalFamily.actualBoundary PhysicalFamily.rawNormal
  dsimp only
  rw [actual_two_chart_normal_causal F C P S M A]

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
