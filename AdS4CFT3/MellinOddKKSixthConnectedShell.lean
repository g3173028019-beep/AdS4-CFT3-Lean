import AdS4CFT3.MellinOddKKSixthJoinedPrefix6
import AdS4CFT3.MellinOddKKSixthConnectedReadings
/-!
# Full measured sixth triangle of connected charge-spin responses

Validated sixth-shell dynamics supplies the q=5,J=2 and q=6,J=0
inputs that used to enter only as forecasts. Their higher connected
responses are extracted from the actual finite Ward data and compared
at growing odd physical charge. The one-loop optical moment is not
being inserted into either tree-level response.
-/
namespace AdS4CFT3.MellinOddKKSixthConnectedShell
open Filter
open scoped Topology
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKSixthFiniteSource (Archive)
open MellinOddKKSixthConnectedReadings (Measurements connected)
open MellinOddKKConnectedChargeLimit (offset)
noncomputable section
theorem all_rows (earlier:∀b,Archive (oddCharge b)) {q l:ℕ} (qp:0<q) (d:q+l≤6)
    (A:ℕ→ℝ) (Y:ℕ→ℕ→ℕ→ℝ) (nz:∀b,A b≠0) (W:Measurements A Y q l):
    Tendsto (fun b:ℕ=>connected (Y b) q l-((q-1).factorial:ℝ)*(oddCharge b:ℝ)) atTop (𝓝 (offset q l:ℝ)):=by
  apply MellinOddKKSixthConnectedReadings.compensated qp d _ A Y nz W
  intro b k hk
  exact MellinOddKKSixthJoinedPrefix6.rows
    (show 1<oddCharge b by unfold oddCharge;linarith [Nat.cast_nonneg (α:=ℚ) b])
    (earlier b) (by omega) (by omega)
theorem fifth (earlier:∀b,Archive (oddCharge b)) (A:ℕ→ℝ) (Y:ℕ→ℕ→ℕ→ℝ)
    (nz:∀b,A b≠0) (W:Measurements A Y 5 1):
    Tendsto (fun b:ℕ=>connected (Y b) 5 1-24*(oddCharge b:ℝ)) atTop (𝓝 (-10028596/2403401)):=by
  simpa [offset,Nat.factorial] using all_rows earlier (q:=5) (l:=1) (by decide) (by decide) A Y nz W
theorem scalar (earlier:∀b,Archive (oddCharge b)) (A:ℕ→ℝ) (Y:ℕ→ℕ→ℕ→ℝ)
    (nz:∀b,A b≠0) (W:Measurements A Y 6 0):
    Tendsto (fun b:ℕ=>connected (Y b) 6 0-120*(oddCharge b:ℝ)) atTop (𝓝 (8843246428/42567525)):=by
  simpa [offset,Nat.factorial] using all_rows earlier (q:=6) (l:=0) (by decide) (by decide) A Y nz W
#print axioms scalar
end
end AdS4CFT3.MellinOddKKSixthConnectedShell
