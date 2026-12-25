import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusFixedKPhysicalInvariants
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusDrivenClosedEF
/-!
# Actual arbitrary six-source full analytic-neighborhood fixed-momentum solution
At every charged subextremal background and every fixed
nonzero momentum, both real physical master roots have the
same genuine two-sided frequency disk about zero. Every
frequency there and every six-source vector admits the real
original component solution, true C² regular metric/gauge
representative and all 16+4 equations through the horizon.
The full true original UV trace matches the analytic density
readout. No small-momentum or causal frequency restriction.
-/
noncomputable section
set_option maxHeartbeats 145000
open Real Complex Set Metric
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar

theorem actual_fixed_K_full_driven (F:PhysicalFamily) {s:ℂ}
    (P:FixedBothPolarDomain F.a F.K F.apos.le F.hot s)
    (M:MetricSources) (A:ElectricSources):
    ∃ψ ψd v vd:ℝ→ℂ,ContinuedDrivenEF F s M A (fixedNormalCurve F M A s) ψ ψd v vd:=by
  obtain ⟨ψ,ψd,v,vd,R,B⟩:=actual_fixed_K_coupled_fourth F P M A
  exact ⟨ψ,ψd,v,vd,continued_driven_full_EF F M A R B⟩

theorem actual_fixed_K_full_crossing_disk (F:PhysicalFamily):
    ∃δ:ℝ,0<δ∧∀s∈ball (0:ℂ) δ,∀M:MetricSources,∀A:ElectricSources,
      ∃ψ ψd v vd:ℝ→ℂ,ContinuedDrivenEF F s M A (fixedNormalCurve F M A s) ψ ψd v vd:=by
  obtain ⟨δ,D,H⟩:=fixed_both_polar_no_pole_disk F.apos F.hot F.Kpos
  exact ⟨δ,D,fun s S M A=>actual_fixed_K_full_driven F (H s S) M A⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
