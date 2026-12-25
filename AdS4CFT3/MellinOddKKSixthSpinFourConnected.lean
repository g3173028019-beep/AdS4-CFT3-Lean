import AdS4CFT3.MellinOddKKSixthJoinedPrefix4
import AdS4CFT3.MellinOddKKSixthConnectedReadings
/-!
# Fourth connected radial response for the newly reached physical spin four
The old fourth and fifth triangles did not include the leading q=4,J=4
primary; only the completed source ray removes that hypothesis. The
physical leading term is 6p; the intercept below survives cancellation
of four orders of growing raw responses.
-/
namespace AdS4CFT3.MellinOddKKSixthSpinFourConnected
open Filter
open scoped Topology
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKSixthFiniteSource (Archive)
open MellinOddKKSixthConnectedReadings (Measurements connected)
noncomputable section
theorem fourth (earlier:∀b,Archive (oddCharge b)) (A:ℕ→ℝ) (Y:ℕ→ℕ→ℕ→ℝ)
    (nz:∀b,A b≠0) (W:Measurements A Y 4 2):
    Tendsto (fun b:ℕ=>connected (Y b) 4 2-6*(oddCharge b:ℝ)) atTop
      (𝓝 (474621567/42063593)):=by
  have core:=MellinOddKKSixthConnectedReadings.compensated (q:=4) (l:=2) (by decide) (by decide)
    (fun b k hk=>MellinOddKKSixthJoinedPrefix4.rows
      (show 1<oddCharge b by unfold oddCharge;linarith [Nat.cast_nonneg (α:=ℚ) b])
      (earlier b) (by omega) hk) A Y nz W
  simpa [MellinOddKKConnectedChargeLimit.offset,Nat.factorial] using core
#print axioms fourth
end
end AdS4CFT3.MellinOddKKSixthSpinFourConnected
