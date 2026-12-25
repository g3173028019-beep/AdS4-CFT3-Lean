import AdS4CFT3.MellinOddKKFourthRadialChargeThreeEdgeWaves
import AdS4CFT3.MellinOddKKFourthRadialChargeThreeInteriorWaves
import AdS4CFT3.MellinOddKKFourthRadialChargeThreeClippedJ2K1
import AdS4CFT3.MellinOddKKFourthRadialChargeThreeClippedJ4K1
import AdS4CFT3.MellinOddKKFourthRadialChargeThreeClippedJ4K2
import AdS4CFT3.MellinOddKKFourthRadialChargeThreeClippedJ6K1
import AdS4CFT3.MellinOddKKFourthRadialChargeThreeClippedJ6K2
import AdS4CFT3.MellinOddKKFourthRadialChargeThreeClippedJ6K3
/-!
# All physical fourth-depth p3 descendant waves, including clips

The exact regular-spin marked inverse and the separately checked
original clipped shell values apply at every admissible even
spin. No low-spin analytic continuation is assumed.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeThreeAllWaves
open MellinOddKKChargeReadout (head₀ a₀)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKFourthRadialChargeThreeEdgeWaves (W0 W3 W4)
open MellinOddKKFourthRadialChargeThreeInteriorWaves (W1 W2)
open MellinOddKKPrunedShellPhysicalTransfer (direct)
noncomputable section

theorem one (u:ℕ) (H:1≤u):transfer 3 0 (2*u) 4 (2*(u-1))=head₀ 3 0 (2*u)*W1 (2*u:ℕ):=by
  by_cases E:4≤u
  · exact MellinOddKKFourthRadialChargeThreeInteriorWaves.actualOne u E
  · have P:=MellinOddKKPrunedShellPhysicalTransfer.actual_in_band 3 0 u 4 (2*(u-1)) (by norm_num) (by omega)
    norm_num only [Nat.cast_ofNat,Nat.cast_zero,add_zero,a₀,show ((3:ℚ)+4)/2=7/2 by norm_num] at P
    rw [P]
    have T:u=1∨u=2∨u=3:=by omega
    rcases T with rfl|rfl|rfl
    · rw [MellinOddKKFourthRadialChargeThreeClippedJ2K1.exact];norm_num [W1]
    · rw [MellinOddKKFourthRadialChargeThreeClippedJ4K1.exact];norm_num [W1]
    · rw [MellinOddKKFourthRadialChargeThreeClippedJ6K1.exact];norm_num [W1]

theorem two (u:ℕ) (H:2≤u):transfer 3 0 (2*u) 4 (2*(u-2))=head₀ 3 0 (2*u)*W2 (2*u:ℕ):=by
  by_cases E:4≤u
  · exact MellinOddKKFourthRadialChargeThreeInteriorWaves.actualTwo u E
  · have P:=MellinOddKKPrunedShellPhysicalTransfer.actual_in_band 3 0 u 4 (2*(u-2)) (by norm_num) (by omega)
    norm_num only [Nat.cast_ofNat,Nat.cast_zero,add_zero,a₀,show ((3:ℚ)+4)/2=7/2 by norm_num] at P
    rw [P]
    have T:u=2∨u=3:=by omega
    rcases T with rfl|rfl
    · rw [MellinOddKKFourthRadialChargeThreeClippedJ4K2.exact];norm_num [W2]
    · rw [MellinOddKKFourthRadialChargeThreeClippedJ6K2.exact];norm_num [W2]

theorem three (u:ℕ) (H:3≤u):transfer 3 0 (2*u) 4 (2*(u-3))=head₀ 3 0 (2*u)*W3 (2*u:ℕ):=by
  by_cases E:4≤u
  · exact MellinOddKKFourthRadialChargeThreeEdgeWaves.actualNear u E
  · have T:u=3:=by omega
    subst u
    have P:=MellinOddKKPrunedShellPhysicalTransfer.actual_in_band 3 0 3 4 0 (by norm_num) (by omega)
    norm_num only [Nat.cast_ofNat,Nat.cast_zero,add_zero,a₀,show ((3:ℚ)+4)/2=7/2 by norm_num] at P
    rw [P,MellinOddKKFourthRadialChargeThreeClippedJ6K3.exact]
    norm_num [W3]

theorem zero (u:ℕ):transfer 3 0 (2*u) 4 (2*u)=head₀ 3 0 (2*u)*W0 (2*u:ℕ):=
  MellinOddKKFourthRadialChargeThreeEdgeWaves.actualSame u

theorem four (u:ℕ) (H:4≤u):transfer 3 0 (2*u) 4 (2*(u-4))=head₀ 3 0 (2*u)*W4 (2*u:ℕ):=
  MellinOddKKFourthRadialChargeThreeEdgeWaves.actualLow u H

#print axioms one
#print axioms two
#print axioms three
end
end AdS4CFT3.MellinOddKKFourthRadialChargeThreeAllWaves
