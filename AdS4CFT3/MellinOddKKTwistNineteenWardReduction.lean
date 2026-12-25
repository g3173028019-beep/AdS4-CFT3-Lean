import AdS4CFT3.MellinOddKKFixedShellAmputation
import AdS4CFT3.MellinOddKKNextTwistBalance
/-!
# Actual twist-nineteen tree sources, with independent loop consistency test

Only two new charge-local diagonals enter. At charge 3 all 36 older
ancestors through degree seven are imported from its existing on-shell
measurement. At charge 5 the 28 older ancestors through degree six
are imported. The remaining 9+8 entries are computed outward with
the original four-leg Einstein contraction. Neither the mixed quartic
nor its scalar normalization is used to compute these two scalars.
-/
namespace AdS4CFT3.MellinOddKKTwistNineteenWardReduction
open MellinOddKKFixedShellAmputation (Grid grow interior scalar complete)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKSixthFiniteSource (Archive)
open MellinOddKKFiniteTwistTreeLoop (Inputs observe primary)
open MellinOddKKFiniteTwistCutFrame (loop)

def base3:Grid:=MellinOddKKSeventhLocalCompletion.patch 3 MellinOddKKSeventhInwardCharge3.row
def base5:Grid:=MellinOddKKSixthTriangle.table 5
def inward3:ℚ:=interior 3 8 base3
def inward5:ℚ:=interior 5 7 base5

theorem earlier3 (H:Archive 3) (i j:ℕ) (d:i+j<8):spectrum 3 i j=base3 i j:=
  MellinOddKKSeventhInwardCharge3.complete (MellinOddKKSixthAnchorRecovery.small H) i j (by omega)
theorem earlier5 (H:Archive 5) (i j:ℕ) (d:i+j<7):spectrum 5 i j=base5 i j:=
  MellinOddKKSixthFullCharge5.actual H i j (by omega)
theorem shell3 (H:Archive 3) {i j:ℕ} (d:i+j≤8):spectrum 3 i j=grow 3 8 base3 9 i j:=
  complete (earlier3 H) d
theorem shell5 (H:Archive 5) {i j:ℕ} (d:i+j≤7):spectrum 5 i j=grow 5 7 base5 8 i j:=
  complete (earlier5 H) d
theorem sources (H:Inputs 8):primary 0 8=inward3 ∧ primary 1 7=inward5:=by
  have p:oddCharge 0=3:=by norm_num [oddCharge]
  have q:oddCharge 1=5:=by norm_num [oddCharge]
  have a:=H 0 (by decide)
  have b:=H 1 (by decide)
  unfold primary;rw [p,q];rw [p] at a;rw [q] at b
  exact ⟨scalar (earlier3 a),scalar (earlier5 b)⟩

/-- An implementable and independent test, before attaching the exact
output of the two original-source computations. -/
theorem residual (H:Inputs 8):
    observe 8 (fun _=>1)=loop 8 ↔ inward3+(350/221)*inward5=75225888679690/129298902447:=by
  rw [MellinOddKKNextTwistBalance.test H,(sources H).1,(sources H).2]
#print axioms sources
#print axioms residual
end AdS4CFT3.MellinOddKKTwistNineteenWardReduction
