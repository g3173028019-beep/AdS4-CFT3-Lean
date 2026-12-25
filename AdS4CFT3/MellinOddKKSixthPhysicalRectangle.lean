import AdS4CFT3.MellinOddKKSixthJoinedPrefix3
import AdS4CFT3.MellinOddKKFourChannelMatrix
/-! # The measured four-channel rectangle, after the q=3, J=6 source closes
The last entry of this rectangle was not available in the old fifth
triangle. The only upstream physical data now needed are the archived
fifth triangle, the old two sixth-spin entries, and their checked point
receipts. The real block expansion on the finite q≤3 part is enough.
-/
namespace AdS4CFT3.MellinOddKKSixthPhysicalRectangle
open Filter
open scoped Topology
open MellinOddKKSixthFiniteSource (Archive Expansion)
open MellinOddKKFourChannelMatrix (known physical block calibrated)
open MellinOddKKChargeValuation (oddCharge)
noncomputable section
theorem covered {p:ℚ} (hp:1<p) (H:Archive p):known p:=by
  intro q j hq hj
  exact MellinOddKKSixthJoinedPrefix3.rows hp H (by omega) hq
theorem rank {p:ℚ} (hp:1<p) (H:Archive p):(physical p).rank=4:=
  MellinOddKKFourChannelMatrix.physical_rank hp (covered hp H)
theorem actual_real {p:ℚ} (hp:1<p) (H:Archive p) {g:ℕ→ℕ→ℝ} (E:Expansion 3 p g):
    (block g).rank=4:=by
  have Q:block g=physical p:=by
    ext i j
    exact MellinOddKKSixthFiniteSource.recover hp E i.val j.val
      (by have:=i.isLt;have:=j.isLt;omega) (by have:=i.isLt;omega)
  rw [Q,rank hp H]
theorem conditioned (A:∀b,Archive (oddCharge b)):
    Tendsto (fun b=>(oddCharge b:ℝ)^6*(calibrated (oddCharge b)).det) atTop (𝓝 (256/124479355)):=by
  apply MellinOddKKFourChannelMatrix.compensated
  intro b
  have p:1<oddCharge b:=by unfold oddCharge;linarith [Nat.cast_nonneg (α:=ℚ) b]
  exact covered p (A b)
#print axioms actual_real
end
end AdS4CFT3.MellinOddKKSixthPhysicalRectangle
