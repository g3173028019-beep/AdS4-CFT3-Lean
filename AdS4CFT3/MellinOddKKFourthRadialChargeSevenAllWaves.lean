import AdS4CFT3.MellinOddKKFourthRadialChargeSevenInteriorWaves
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenEdgeK0
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenEdgeK2
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenEdgeK3
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenEdgeK4
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenClippedJ2K1
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenClippedJ4K1
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenClippedJ4K2
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenClippedJ6K1
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenClippedJ6K2
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenClippedJ6K3
/-!
# Complete genuine charge-7, depth-4 normalized wave family

Every allowed even target at the fixed inward depth uses its
actual regular all-spin expression or the independently evaluated
original clipped physical support. The normalized direct projection
also transports to other charge/radial labels with the same
absolute angular parameter, without assuming the same CFT head.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeSevenAllWaves
open MellinOddKKPrunedShellPhysicalTransfer (direct)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKChargeReadout (head₀ a₀)
noncomputable section

def W (J:ℚ):ℕ→ℚ
  | 0=>MellinOddKKFourthRadialChargeSevenEdgeK0.W J
  | 1=>MellinOddKKFourthRadialChargeSevenInteriorWaves.W1 J
  | 2=>MellinOddKKFourthRadialChargeSevenEdgeK2.W J
  | 3=>MellinOddKKFourthRadialChargeSevenEdgeK3.W J
  | 4=>MellinOddKKFourthRadialChargeSevenEdgeK4.W J
  | _=>0

theorem regular0 (j:ℕ):
    direct (11/2) (2*j) 4 (2*(j-0))=W (2*j:ℕ) 0:=by
  have E:=MellinOddKKPrunedShellPhysicalTransfer.actual_in_band 7 0 j 4 (2*(j-0)) (by norm_num) (by omega)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,add_zero,a₀,show ((7:ℚ)+4)/2=11/2 by norm_num,Nat.sub_zero] at E
  have T:=MellinOddKKFourthRadialChargeSevenEdgeK0.actual j
  rw [E] at T
  have P:head₀ 7 0 (2*j)≠0:=(MellinOddKKFiniteWardWindow.head_pos (by norm_num:1<(7:ℚ)) 0 (2*j)).ne'
  exact mul_left_cancel₀ P T

theorem regular2 (j:ℕ) (H:4≤j):
    direct (11/2) (2*j) 4 (2*(j-2))=W (2*j:ℕ) 2:=by
  have E:=MellinOddKKPrunedShellPhysicalTransfer.actual_in_band 7 0 j 4 (2*(j-2)) (by norm_num) (by omega)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,add_zero,a₀,show ((7:ℚ)+4)/2=11/2 by norm_num,Nat.sub_zero] at E
  have T:=MellinOddKKFourthRadialChargeSevenEdgeK2.actual j H
  rw [E] at T
  have P:head₀ 7 0 (2*j)≠0:=(MellinOddKKFiniteWardWindow.head_pos (by norm_num:1<(7:ℚ)) 0 (2*j)).ne'
  exact mul_left_cancel₀ P T

theorem regular3 (j:ℕ) (H:4≤j):
    direct (11/2) (2*j) 4 (2*(j-3))=W (2*j:ℕ) 3:=by
  have E:=MellinOddKKPrunedShellPhysicalTransfer.actual_in_band 7 0 j 4 (2*(j-3)) (by norm_num) (by omega)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,add_zero,a₀,show ((7:ℚ)+4)/2=11/2 by norm_num,Nat.sub_zero] at E
  have T:=MellinOddKKFourthRadialChargeSevenEdgeK3.actual j H
  rw [E] at T
  have P:head₀ 7 0 (2*j)≠0:=(MellinOddKKFiniteWardWindow.head_pos (by norm_num:1<(7:ℚ)) 0 (2*j)).ne'
  exact mul_left_cancel₀ P T

theorem regular4 (j:ℕ) (H:4≤j):
    direct (11/2) (2*j) 4 (2*(j-4))=W (2*j:ℕ) 4:=by
  have E:=MellinOddKKPrunedShellPhysicalTransfer.actual_in_band 7 0 j 4 (2*(j-4)) (by norm_num) (by omega)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,add_zero,a₀,show ((7:ℚ)+4)/2=11/2 by norm_num,Nat.sub_zero] at E
  have T:=MellinOddKKFourthRadialChargeSevenEdgeK4.actual j H
  rw [E] at T
  have P:head₀ 7 0 (2*j)≠0:=(MellinOddKKFiniteWardWindow.head_pos (by norm_num:1<(7:ℚ)) 0 (2*j)).ne'
  exact mul_left_cancel₀ P T

theorem direct_exact (j k:ℕ) (K:k≤4) (J:k≤j):
    direct (11/2) (2*j) 4 (2*(j-k))=W (2*j:ℕ) k:=by
  interval_cases k
  · exact regular0 j
  · by_cases H:4≤j
    · exact MellinOddKKFourthRadialChargeSevenInteriorWaves.direct1 j H
    · have T:j≤3:=by omega
      interval_cases j
      · rw [MellinOddKKFourthRadialChargeSevenClippedJ2K1.exact]
        norm_num [W,MellinOddKKFourthRadialChargeSevenInteriorWaves.W1]
      · rw [MellinOddKKFourthRadialChargeSevenClippedJ4K1.exact]
        norm_num [W,MellinOddKKFourthRadialChargeSevenInteriorWaves.W1]
      · rw [MellinOddKKFourthRadialChargeSevenClippedJ6K1.exact]
        norm_num [W,MellinOddKKFourthRadialChargeSevenInteriorWaves.W1]
  · by_cases H:4≤j
    · exact regular2 j H
    · have T:j≤3:=by omega
      interval_cases j
      · rw [MellinOddKKFourthRadialChargeSevenClippedJ4K2.exact]
        norm_num [W,MellinOddKKFourthRadialChargeSevenEdgeK2.W]
      · rw [MellinOddKKFourthRadialChargeSevenClippedJ6K2.exact]
        norm_num [W,MellinOddKKFourthRadialChargeSevenEdgeK2.W]
  · by_cases H:4≤j
    · exact regular3 j H
    · have T:j≤3:=by omega
      interval_cases j
      · rw [MellinOddKKFourthRadialChargeSevenClippedJ6K3.exact]
        norm_num [W,MellinOddKKFourthRadialChargeSevenEdgeK3.W]
  · by_cases H:4≤j
    · exact regular4 j H
    · omega

theorem actual (p i j k:ℕ) (hp:1<(p:ℚ)) (A:a₀ p+i=(11/2:ℚ)) (K:k≤4) (J:k≤j):
    transfer p i (2*j) 4 (2*(j-k))=head₀ p i (2*j)*W (2*j:ℕ) k:=by
  rw [MellinOddKKPrunedShellPhysicalTransfer.actual_in_band p i j 4 _ hp (by omega),
    A,direct_exact j k K J]

#print axioms actual
end
end AdS4CFT3.MellinOddKKFourthRadialChargeSevenAllWaves
