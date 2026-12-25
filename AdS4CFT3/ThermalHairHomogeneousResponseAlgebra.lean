import AdS4CFT3.ThermalHairHomogeneousActualJostClosedFrequency
import Mathlib.Analysis.Meromorphic.Basic

/-! Quotients of actual homogeneous analytic and closed-continuous BF traces. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex ComplexConjugate
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

def openLaplace:Set ℂ:={z:ℂ | 0<z.re}
def actualDirichletResponse (α β:ℂ→ℂ) (z:ℂ):ℂ:=β z/α z
def actualRobinSource (κ:ℝ) (α β:ℂ→ℂ) (z:ℂ):ℂ:=(κ:ℂ)*α z-β z
def actualRobinResponse (κ:ℝ) (α β:ℂ→ℂ) (z:ℂ):ℂ:=α z/actualRobinSource κ α β z

theorem actual_homogeneous_analytic_responses {α β:ℂ→ℂ}
    (A:∀z∈openLaplace,AnalyticAt ℂ α z∧AnalyticAt ℂ β z) (κ:ℝ):
    MeromorphicOn (actualDirichletResponse α β) openLaplace∧
      MeromorphicOn (actualRobinResponse κ α β) openLaplace:=by
  constructor
  · intro z hz
    exact (A z hz).2.meromorphicAt.div (A z hz).1.meromorphicAt
  · intro z hz
    have D:AnalyticAt ℂ (actualRobinSource κ α β) z:=(analyticAt_const.mul (A z hz).1).sub (A z hz).2
    exact (A z hz).1.meromorphicAt.div D.meromorphicAt

theorem actual_homogeneous_closed_response_continuity {α β:ℂ→ℂ}
    (A:ContinuousOn α closedLaplace) (B:ContinuousOn β closedLaplace)
    {z:ℂ} (zp:z∈closedLaplace) (κ:ℝ) (an:α z≠0) (rn:actualRobinSource κ α β z≠0):
    ContinuousWithinAt (actualDirichletResponse α β) closedLaplace z∧
      ContinuousWithinAt (actualRobinResponse κ α β) closedLaplace z:=by
  have D:ContinuousWithinAt (actualRobinSource κ α β) closedLaplace z:=
    (continuousWithinAt_const.mul (A z zp)).sub (B z zp)
  exact ⟨(B z zp).div (A z zp) an,(A z zp).div D rn⟩

#print axioms actual_homogeneous_analytic_responses
end AdS4CFT3.Scalar.Thermal.Homogeneous
