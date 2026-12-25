import AdS4CFT3.MellinOddKKSixthSpinTwelveRay
/-!
# Remaining dynamical input at q=1,J=10 on the sixth diagonal

The first radial wave depends on the newly established leading
spin-twelve ancestor. Its finite interpolation degree is 79, hence a
collection of 80 exact regular charge equations suffices. This provides
a stable interface for completed incremental node certificates; it
does not itself assert that replaying a smaller subset proves the ray.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialFrontier
open MellinOddKKSixthTriangle (table model)
open MellinOddKKCompactDegreeCircuit (residual)
open MellinOddKKHigherRowCertificate (Replays)
open MellinOddKKTriangularReplay (cell)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKCertifiedRowPrefix (interval concatenate to_replays)
set_option maxHeartbeats 90000000
set_option maxRecDepth 200000

theorem budget:(residual model 1 5).cap=79 ∧ MellinChargeRayCertificate.boundary (residual model 1 5)≤1:=by
  constructor <;> decide +kernel

theorem edge_from (h:Replays table 1 5 80) {p:ℚ} (hp:1<p):cell p (table p) 1 5=table p 1 5:=
  MellinOddKKCompactDegreeCircuit.certified model table MellinOddKKSixthTriangle.valuation 1 5 80
    budget.2 (budget.1.trans_lt (by decide)) h hp

theorem spectrum_from (h:Replays table 1 5 80) {p:ℚ} (hp:1<p) {q l:ℕ} (d:q+l≤6) (r:q≤1):
    spectrum p q l=table p q l:=by
  apply MellinOddKKCertifiedRowPrefix.step p 5 1 (MellinOddKKFifthTriangle.table p) (table p)
    (fun _ _ h'=>MellinOddKKFifthCompleteMatch.source hp h') (MellinOddKKSixthTriangle.lower p)
    _ q l d r
  intro i j sum bound
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bound with rfl|rfl
  · obtain rfl:j=6:=by omega
    exact MellinOddKKSixthSpinTwelveRay.edge hp
  · obtain rfl:j=5:=by omega
    exact edge_from h hp

theorem resume (n:ℕ) (small:n≤80) (verified:interval table 1 5 0 n) (suffix:interval table 1 5 n (80-n))
    {p:ℚ} (hp:1<p):spectrum p 1 5=MellinOddKKSixthTriangle.spin10 p :=by
  have whole:interval table 1 5 0 80 :=by
    have cat:=concatenate verified (show interval table 1 5 (0+n) (80-n) by simpa only [Nat.zero_add] using suffix)
    simpa only [show n+(80-n)=80 by omega] using cat
  exact spectrum_from (to_replays whole) hp (by decide) (by decide)

#print axioms budget
#print axioms resume
end AdS4CFT3.MellinOddKKSixthRadialFrontier
