import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusTwoChartPhysicalInvariants
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusDrivenClosedEF
/-!
# True arbitrary six-source bulk solution across nonstatic Fourier axis
Every fixed physical nonzero momentum at positive
nonextremal charge, every Fourier center |s₀|<κ/4, admits
a real genuine analytic two-root neighborhood in which
every six-source vector gives the original actual component
solution and closed EF 16+4 covariant equations. This is
a true crossing solution, not just limiting absorption.
-/
noncomputable section
set_option maxHeartbeats 145000
open Real Complex Set Metric
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar

theorem actual_two_chart_full_driven (F:PhysicalFamily) (C:TwoPolarCharts F.a F.K F.apos.le F.hot)
    {s:ℂ} (P:s∈C.domain) (M:MetricSources) (A:ElectricSources):
    ∃ψ ψd v vd:ℝ→ℂ,ContinuedDrivenEF F s M A (twoChartNormalCurve F C M A s) ψ ψd v vd:=by
  obtain ⟨ψ,ψd,v,vd,R,B⟩:=actual_two_chart_coupled_fourth F C P M A
  exact ⟨ψ,ψd,v,vd,continued_driven_full_EF F M A R B⟩

theorem actual_Fourier_full_crossing_disk (F:PhysicalFamily) {s₀:ℂ}
    (S:s₀∈frobOpenDisk F.a) (Axis:s₀.re=0):
    let C:=twoFrequencyCharts F.a F.K F.apos.le F.hot s₀
    ∃δ:ℝ,0<δ∧∀s∈ball s₀ δ,∀M:MetricSources,∀A:ElectricSources,
      ∃ψ ψd v vd:ℝ→ℂ,ContinuedDrivenEF F s M A (twoChartNormalCurve F C M A s) ψ ψd v vd:=by
  dsimp only
  obtain ⟨δ,D,H⟩:=two_Fourier_charts_polefree_disk F.apos F.hot F.Kpos S Axis
  exact ⟨δ,D,fun s S M A=>actual_two_chart_full_driven F _ (H S) M A⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
