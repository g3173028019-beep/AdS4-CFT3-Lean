import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusHalfStripInvariants
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusFourierFullDriven
/-! Every finite Fourier center at arbitrary physical K>0, 0<a<3, has a genuine open complex physical six-source driven neighborhood, including true original closed 16+4 EF equations. -/
noncomputable section
set_option maxHeartbeats 165000
open Real Complex Set Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar HotDarboux
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

theorem actual_incoming_full_driven (F:PhysicalFamily) (C:TwoPolarCharts F.a F.K F.apos.le F.hot)
    {s:ℂ} (P:s∈C.incomingDomain) (M:MetricSources) (A:ElectricSources):
    ∃ψ ψd v vd:ℝ→ℂ,ContinuedDrivenEF F s M A (twoChartNormalCurve F C M A s) ψ ψd v vd:=by
  obtain ⟨ψ,ψd,v,vd,R,B⟩:=actual_incoming_coupled_fourth F C P M A
  exact ⟨ψ,ψd,v,vd,continued_driven_full_EF F M A R B⟩

theorem actual_incoming_full_crossing_disk (F:PhysicalFamily) {s₀:ℂ}
    (Axis:s₀.re=0):
    let C:=twoFrequencyCharts F.a F.K F.apos.le F.hot s₀
    ∃δ:ℝ,0<δ∧∀s∈ball s₀ δ,∀M:MetricSources,∀A:ElectricSources,
      ∃ψ ψd v vd:ℝ→ℂ,ContinuedDrivenEF F s M A (twoChartNormalCurve F C M A s) ψ ψd v vd:=by
  dsimp only
  obtain ⟨δ,D,H⟩:=two_incoming_Fourier_charts_polefree_disk F.apos F.hot F.Kpos Axis
  exact ⟨δ,D,fun s S M A=>actual_incoming_full_driven F _ (H S) M A⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
