import AdS4CFT3.MellinOddKKSixthArchiveInputs
import AdS4CFT3.MellinOddKKSixthFreshRawMatch
/-!
# The six-shell optical edge with named physical archive discharge

The dependency boundary is only the known fifth triangle, the top two
sixth spins, and two legacy point equations. `known` discharges these
by their original public theorem names without another node replay.
This source adapter does not promote edge moments to a distribution.
-/
namespace AdS4CFT3.MellinOddKKMeasuredSixthCut
open Filter
open scoped Topology
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKSixthChargeUnits (Raw observed)
noncomputable section
private theorem historical:MellinOddKKSixthFreshRawMatch.Earlier:=
  fun b=>MellinOddKKSixthArchiveInputs.known (by
    unfold oddCharge;linarith [Nat.cast_nonneg (α:=ℚ) b])

theorem actual :
    Tendsto (fun b=>(MellinOddKKSixthSevenRawBins.measured b:ℝ)) atTop (𝓝 (125520/1001)) ∧
    Tendsto MellinOddKKSixthRawLimit.optical (𝓝[<] 1) (𝓝 (125520/1001)) :=
  MellinOddKKSixthFreshRawMatch.independent historical
theorem finite :
    (∀b,125520/1001<(MellinOddKKSixthSevenRawBins.measured b:ℝ)) ∧
    Tendsto (fun b:ℕ=>((b:ℝ)+6)*((MellinOddKKSixthSevenRawBins.measured b:ℝ)-125520/1001))
      atTop (𝓝 (2171280/1001)) :=
  MellinOddKKSixthFreshRawMatch.finite_and_rate historical
theorem density (A:ℕ→ℝ) (nz:∀k,A k≠0) (Y:ℕ→ℕ→ℕ→ℝ) (ward:∀k,Raw (oddCharge k) (A k) (Y k)):
    Tendsto (fun b=>MellinMixedKKPhysicalChargeDensity.K*Real.sqrt 2/720*observed A Y b)
      atTop (𝓝 (16736*Real.sqrt 2/(2145*Real.pi))) ∧
    Tendsto (MellinMixedKKThresholdPhaseJet.residual 6) (𝓝[<] 1)
      (𝓝 (16736*Real.sqrt 2/(2145*Real.pi))) :=
  MellinOddKKSixthFreshRawMatch.physical_density historical A nz Y ward
#print axioms actual
#print axioms density
end
end AdS4CFT3.MellinOddKKMeasuredSixthCut
