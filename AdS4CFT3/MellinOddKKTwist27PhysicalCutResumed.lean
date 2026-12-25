import AdS4CFT3.MellinOddKKTwist27NewRowsResumed
import AdS4CFT3.MellinOddKKTwist27ScalarCutResumed
/-!
# Actual τ27 scalar physical cut with only historical inputs

Every newly missing original source row is attached using the already
checked independent new strips. The only remaining inputs are exact
historical source receipts, independently checked before the cloud
artifact reset: old lower physical triangles, 55 original new row
exports, exact saved strip/conversion exports, and the restricted
physical sixth triangle at higher charges. No new physicality input
or candidate cut equality is left to assume.
-/
namespace AdS4CFT3.MellinOddKKTwist27PhysicalCutResumed
open Finset
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKFiniteTwistCutFrame (tree loop charge)
open MellinOddKKTwist27SpectrumResumed (Earlier SavedRows)
open MellinOddKKTwist27NewRowsResumed (SavedPieces rows)
open MellinOddKKTwist27ScalarCutResumed (Higher)
open MellinOddKKTwist27Measure (scalar mass share loopValue)
open MellinOddKKFastClosedTower (evaluate)
noncomputable section

theorem source (old:Earlier) (saved:SavedRows) (pieces:SavedPieces)
    (high:Higher) {b:ℕ} (B:b≤12):
    spectrum (oddCharge b) (12-b) 0=scalar b (12-b):=
  MellinOddKKTwist27ScalarCutResumed.source old saved (rows pieces) high B

theorem mass_entry (old:Earlier) (saved:SavedRows) (pieces:SavedPieces)
    (high:Higher) {b:ℕ} (B:b≤12):
    tree (fun c q=>spectrum (oddCharge c) q 0) 12 b=mass b:=
  MellinOddKKTwist27ScalarCutResumed.actual_mass old saved (rows pieces) high B

theorem cut (old:Earlier) (saved:SavedRows) (pieces:SavedPieces) (high:Higher):
    (∑b∈range 13,tree (fun c q=>spectrum (oddCharge c) q 0) 12 b)=loop 12:=
  MellinOddKKTwist27ScalarCutResumed.cut old saved (rows pieces) high

theorem exact_cut (old:Earlier) (saved:SavedRows) (pieces:SavedPieces) (high:Higher):
    (∑b∈range 13,tree (fun c q=>spectrum (oddCharge c) q 0) 12 b)=
      699064765294544865511206912000/162490421:=by
  rw [cut old saved pieces high,MellinOddKKTwist27Measure.loop_exact]
  rfl

theorem detectors (old:Earlier) (saved:SavedRows) (pieces:SavedPieces)
    (high:Higher) (F:ℚ→ℚ):
    (∑b∈range 13,tree (fun c q=>spectrum (oddCharge c) q 0) 12 b*F (charge 12 b))=
      loop 12*∑b∈range 13,share b*F (charge 12 b):=
  MellinOddKKTwist27ScalarCutResumed.detectors old saved (rows pieces) high F

theorem computed_cut (old:Earlier) (saved:SavedRows) (pieces:SavedPieces)
    (high:Higher):
    (∑b∈range 13,tree (fun c q=>evaluate (2*c+3) q 0) 12 b)=loop 12:=
  MellinOddKKTwist27ScalarCutResumed.computed_cut old saved (rows pieces) high

#print axioms source
#print axioms mass_entry
#print axioms cut
#print axioms exact_cut
#print axioms detectors
#print axioms computed_cut
end
end AdS4CFT3.MellinOddKKTwist27PhysicalCutResumed
