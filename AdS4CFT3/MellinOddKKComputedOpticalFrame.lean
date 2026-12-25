import AdS4CFT3.MellinOddKKFastClosedTower
import AdS4CFT3.MellinOddKKTwentyThreeActualOptical
/-!
# Absolute odd mixed cuts directly from the all-order rational evaluator

The physical scalar in each channel is the newly proved terminating
Ward evaluation at p=2b+3, q=m−b, spin zero. Hence all candidate grids
can be removed from the definition of the mixed optical cut. The
loop remains independent, the original alternating ACR projection.
This theorem supplies the exact comparison interface for the next
higher twist; it does not assume equality of the two sides there.
-/
namespace AdS4CFT3.MellinOddKKComputedOpticalFrame
open Finset
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKFastClosedTower (evaluate)
open MellinOddKKFiniteTwistCutFrame (tree loop charge)
open MellinOddKKTwentyThreeActualOptical (Higher truth)
open MellinOddKKTwentyOneAssembledSources (Earlier)
noncomputable section

def evaluated (b q:ℕ):ℚ:=evaluate (2*b+3) q 0

theorem scalar (b q:ℕ):evaluated b q=truth b q:=by
  unfold evaluated truth
  rw [MellinOddKKFastClosedTower.actual (2*b+3) (by push_cast;linarith [Nat.cast_nonneg (α:=ℚ) b]) q 0]
  congr 2
  unfold oddCharge
  push_cast
  ring

theorem tree_exact (m b:ℕ):tree evaluated m b=tree truth m b:=by
  unfold tree
  rw [scalar]

def difference (m:ℕ):ℚ:=(∑b∈range (m+1),tree evaluated m b)-loop m

theorem physical_difference (m:ℕ):difference m=(∑b∈range (m+1),tree truth m b)-loop m:=by
  unfold difference
  simp only [tree_exact]

/-- A proof of zero directly for the terminating evaluator is the
actual mixed optical equality at the chosen arbitrary twist. -/
theorem criterion (m:ℕ):difference m=0↔∑b∈range (m+1),tree truth m b=loop m:=by
  rw [physical_difference,sub_eq_zero]

/-- The completed τ23 comparison is consumed exactly once. -/
theorem twentyThree (old:Earlier) (H:Higher):difference 10=0:=by
  rw [criterion]
  exact MellinOddKKTwentyThreeActualOptical.cut old H

def measured (m:ℕ) (f:ℚ→ℚ):ℚ:=∑b∈range (m+1),tree evaluated m b*f (charge m b)

theorem measured_exact (m:ℕ) (f:ℚ→ℚ):measured m f=
    ∑b∈range (m+1),tree truth m b*f (charge m b):=by
  unfold measured
  simp only [tree_exact]

theorem total (m:ℕ):measured m (fun _=>1)=difference m+loop m:=by
  unfold measured difference
  simp only [mul_one,sub_add_cancel]

#print axioms criterion
#print axioms twentyThree
end
end AdS4CFT3.MellinOddKKComputedOpticalFrame
