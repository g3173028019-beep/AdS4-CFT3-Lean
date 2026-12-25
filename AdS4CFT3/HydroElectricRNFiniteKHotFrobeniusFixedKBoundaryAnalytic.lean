import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusFixedKDensityAnalytic
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusFixedKFullDriven
import AdS4CFT3.HydroElectricRNRawBoundaryAnalyticCore
/-!
# True physical covariant retarded matrix has a pole-free fixed-K disk
At any charged subextremal background and any nonzero K,
the true analytically continued original six-source bulk
graph has all actual stress/current boundary components
analytic near s=0. The map uses the original raw Ward
readout and covariant local contacts, agreeing with the
established physical causal boundary response.
-/
noncomputable section
set_option maxHeartbeats 175000
open Real Complex Set Metric
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

def fixedRawNormalCurve (F:PhysicalFamily) (M:MetricSources) (A:ElectricSources) (s:ℂ):NormalCoefficients:=
  let P:=fixedNormalCurve F M A s
  rawWardReadout F.a F.μ F.q (F.w s) M A P.tt P.a_t
def fixedBoundaryCurve (F:PhysicalFamily) (cT cJ:ℂ) (M:MetricSources) (A:ElectricSources)
    (i:PhysicalBoundaryIndex) (s:ℂ):ℂ:=
  boundaryVariation F.a F.μ cT cJ M (fixedRawNormalCurve F M A s) i

lemma physical_frequency_analytic (F:PhysicalFamily) (s:ℂ):AnalyticAt ℂ (F.w) s:=by
  unfold PhysicalFamily.w
  exact (analyticAt_const.mul analyticAt_id).div_const

lemma physical_h_analytic (F:PhysicalFamily) (M:MetricSources) (s:ℂ):AnalyticAt ℂ (F.h M) s:=by
  have W:=physical_frequency_analytic F s
  unfold PhysicalFamily.h invMetric
  have A:AnalyticAt ℂ (fun z=>2*F.w z*(F.q:ℂ)*M.tx) s:=((analyticAt_const.mul W).mul analyticAt_const).mul analyticAt_const
  have B:AnalyticAt ℂ (fun z=>(F.w z)^2*M.xx) s:=(W.pow 2).mul analyticAt_const
  have C:AnalyticAt ℂ (fun z=>((F.q:ℂ)^2-(F.w z)^2)*M.yy) s:=(analyticAt_const.sub (W.pow 2)).mul analyticAt_const
  exact analyticAt_const.mul (((A.add B).sub analyticAt_const).add C)

lemma physical_z_analytic (F:PhysicalFamily) (G:ElectricSources) (s:ℂ):AnalyticAt ℂ (F.z G) s:=by
  unfold PhysicalFamily.z invElectric
  exact analyticAt_const.mul (analyticAt_const.add ((physical_frequency_analytic F s).mul analyticAt_const))

theorem fixed_normal_densities_analytic (F:PhysicalFamily) {s:ℂ}
    (P:FixedBothPolarDomain F.a F.K F.apos.le F.hot s) (M:MetricSources) (A:ElectricSources):
    AnalyticAt ℂ (fun z=>(fixedNormalCurve F M A z).tt) s∧
      AnalyticAt ℂ (fun z=>(fixedNormalCurve F M A z).a_t) s:=by
  obtain ⟨E0,E1,J0,J1⟩:=actual_fixed_density_analytic (ν:=F.μ) F.apos F.hot P
  have H:=physical_h_analytic F M s
  have Z:=physical_z_analytic F A s
  let R:=fixedDensityCurve F.a F.K F.μ F.apos.le F.hot
  have E:AnalyticAt ℂ (fun z=>(R z).energy (F.h M z) (F.z A z)) s:=(E0.mul H).add (E1.mul Z)
  have J:AnalyticAt ℂ (fun z=>(R z).charge (F.h M z) (F.z A z)) s:=(J0.mul H).add (J1.mul Z)
  have C:AnalyticAt ℂ (fun z=>chargeContact F.a F.K F.μ M (F.h M z)) s:=by
    unfold chargeContact
    exact ((analyticAt_const.mul H).add analyticAt_const).sub analyticAt_const
  exact ⟨E.add analyticAt_const,J.add C⟩

theorem fixed_all_boundary_analytic (F:PhysicalFamily) {s:ℂ}
    (P:FixedBothPolarDomain F.a F.K F.apos.le F.hot s)
    (cT cJ:ℂ) (M:MetricSources) (A:ElectricSources) (i:PhysicalBoundaryIndex):
    AnalyticAt ℂ (fixedBoundaryCurve F cT cJ M A i) s:=by
  obtain ⟨E,J⟩:=fixed_normal_densities_analytic F P M A
  exact raw_ward_boundary_analytic (physical_frequency_analytic F s) E J M A i

theorem fixed_boundary_causal (F:PhysicalFamily) {s:ℂ}
    (P:FixedBothPolarDomain F.a F.K F.apos.le F.hot s) (S:s∈closedRight)
    (cT cJ:ℂ) (M:MetricSources) (A:ElectricSources) (i:PhysicalBoundaryIndex):
    fixedBoundaryCurve F cT cJ M A i s=F.actualBoundary S cT cJ M A i:=by
  unfold fixedBoundaryCurve fixedRawNormalCurve PhysicalFamily.actualBoundary PhysicalFamily.rawNormal
  dsimp only
  rw [actual_fixed_normal_causal F P S M A]

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
