import AdS4CFT3.MellinOddKKConnectedRadialClosure
import AdS4CFT3.MellinOddKKSixthFirstRadialRay
/-!
# Distinguishing the measured connected tower from the sixth forecast
The fifth complete spectral triangle and the reconstructed first radial
J=10 ray are referenced by their named source-backed theorems. On the
interior of the sixth diagonal only actual physical sources may remove
the corresponding premise; the optical moment does not stand in for
the missing primary. The construction does not postulate a Gamma law.
-/
namespace AdS4CFT3.MellinOddKKConnectedFiveMeasured
open Filter
open scoped Topology
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKSixthTriangle (table)
open MellinOddKKConnectedChargeLimit (offset)
open MellinOddKKConnectedRadialClosure (actual physical_limit)
theorem measured {q l:ℕ} (qp:0<q) (d:q+l≤5) :
    Tendsto (fun b:ℕ=>actual (oddCharge b) q l-((q-1).factorial:ℝ)*(oddCharge b:ℝ)) atTop
      (𝓝 (offset q l:ℝ)) := by
  apply physical_limit qp (by omega)
  intro b k hk
  have u:k+l≤5:=by omega
  rw [MellinOddKKSixthTriangle.lower _ _ _ u]
  exact MellinOddKKFifthCompleteMatch.complete (MellinOddKKResolvedMixingInvariants.regular b) u
theorem fifth_scalar :
    Tendsto (fun b:ℕ=>actual (oddCharge b) 5 0-24*(oddCharge b:ℝ)) atTop (𝓝 (-194884/31185)) := by
  convert! measured (q:=5) (l:=0) (by decide) (by decide) using 1 <;> norm_num [offset,Nat.factorial]
theorem spin_ten :
    Tendsto (fun b:ℕ=>actual (oddCharge b) 1 5-(oddCharge b:ℝ)) atTop (𝓝 (-1/46)) := by
  have H:=physical_limit (q:=1) (l:=5) (by decide) (by decide)
    (fun b k hk=>MellinOddKKSixthFirstRadialRay.all_prefix (MellinOddKKResolvedMixingInvariants.regular b)
      (by omega) hk)
  simpa [offset] using H
/-- This is the specifically outstanding universal scalar, not an
inference from the two independently checked finite p=3 and 47 slices. -/
theorem sixth_if (scalar:∀b,spectrum (oddCharge b) 6 0=table (oddCharge b) 6 0) :
    Tendsto (fun b:ℕ=>actual (oddCharge b) 6 0-120*(oddCharge b:ℝ)) atTop (𝓝 (8843246428/42567525)) := by
  have H:=physical_limit (q:=6) (l:=0) (by decide) (by decide) (fun b k hk=>by
    rcases lt_or_eq_of_le hk with h|rfl
    · have d:k+0≤5:=by omega
      rw [MellinOddKKSixthTriangle.lower _ _ _ d]
      exact MellinOddKKFifthCompleteMatch.complete (MellinOddKKResolvedMixingInvariants.regular b) d
    · exact scalar b)
  convert! H using 1 <;> norm_num [offset,Nat.factorial]
end AdS4CFT3.MellinOddKKConnectedFiveMeasured
