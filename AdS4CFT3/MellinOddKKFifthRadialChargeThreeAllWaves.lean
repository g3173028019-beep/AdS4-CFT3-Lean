import AdS4CFT3.MellinOddKKFifthRadialChargeThreeInteriorWaves
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeEdgeK0
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeEdgeK3
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeEdgeK4
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeEdgeK5
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeClippedJ2K1
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeClippedJ4K1
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeClippedJ4K2
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeClippedJ6K1
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeClippedJ6K2
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeClippedJ6K3
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeClippedJ8K1
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeClippedJ8K2
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeClippedJ8K3
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeClippedJ8K4
/-!
# Complete genuine charge-3, depth-5 normalized wave family

Every allowed even target at the fixed inward depth uses its
actual regular all-spin expression or the independently evaluated
original clipped physical support. The normalized direct projection
also transports to other charge/radial labels with the same
absolute angular parameter, without assuming the same CFT head.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeThreeAllWaves
open MellinOddKKPrunedShellPhysicalTransfer (direct)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKChargeReadout (head₀ a₀)
noncomputable section

def W (J:ℚ):ℕ→ℚ
  | 0=>MellinOddKKFifthRadialChargeThreeEdgeK0.W J
  | 1=>MellinOddKKFifthRadialChargeThreeInteriorWaves.W1 J
  | 2=>MellinOddKKFifthRadialChargeThreeInteriorWaves.W2 J
  | 3=>MellinOddKKFifthRadialChargeThreeEdgeK3.W J
  | 4=>MellinOddKKFifthRadialChargeThreeEdgeK4.W J
  | 5=>MellinOddKKFifthRadialChargeThreeEdgeK5.W J
  | _=>0

theorem regular0 (j:ℕ):
    direct (7/2) (2*j) 5 (2*(j-0))=W (2*j:ℕ) 0:=by
  have E:=MellinOddKKPrunedShellPhysicalTransfer.actual_in_band 3 0 j 5 (2*(j-0)) (by norm_num) (by omega)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,add_zero,a₀,show ((3:ℚ)+4)/2=7/2 by norm_num,Nat.sub_zero] at E
  have T:=MellinOddKKFifthRadialChargeThreeEdgeK0.actual j
  rw [E] at T
  have P:head₀ 3 0 (2*j)≠0:=(MellinOddKKFiniteWardWindow.head_pos (by norm_num:1<(3:ℚ)) 0 (2*j)).ne'
  exact mul_left_cancel₀ P T

theorem regular3 (j:ℕ) (H:5≤j):
    direct (7/2) (2*j) 5 (2*(j-3))=W (2*j:ℕ) 3:=by
  have E:=MellinOddKKPrunedShellPhysicalTransfer.actual_in_band 3 0 j 5 (2*(j-3)) (by norm_num) (by omega)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,add_zero,a₀,show ((3:ℚ)+4)/2=7/2 by norm_num,Nat.sub_zero] at E
  have T:=MellinOddKKFifthRadialChargeThreeEdgeK3.actual j H
  rw [E] at T
  have P:head₀ 3 0 (2*j)≠0:=(MellinOddKKFiniteWardWindow.head_pos (by norm_num:1<(3:ℚ)) 0 (2*j)).ne'
  exact mul_left_cancel₀ P T

theorem regular4 (j:ℕ) (H:5≤j):
    direct (7/2) (2*j) 5 (2*(j-4))=W (2*j:ℕ) 4:=by
  have E:=MellinOddKKPrunedShellPhysicalTransfer.actual_in_band 3 0 j 5 (2*(j-4)) (by norm_num) (by omega)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,add_zero,a₀,show ((3:ℚ)+4)/2=7/2 by norm_num,Nat.sub_zero] at E
  have T:=MellinOddKKFifthRadialChargeThreeEdgeK4.actual j H
  rw [E] at T
  have P:head₀ 3 0 (2*j)≠0:=(MellinOddKKFiniteWardWindow.head_pos (by norm_num:1<(3:ℚ)) 0 (2*j)).ne'
  exact mul_left_cancel₀ P T

theorem regular5 (j:ℕ) (H:5≤j):
    direct (7/2) (2*j) 5 (2*(j-5))=W (2*j:ℕ) 5:=by
  have E:=MellinOddKKPrunedShellPhysicalTransfer.actual_in_band 3 0 j 5 (2*(j-5)) (by norm_num) (by omega)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,add_zero,a₀,show ((3:ℚ)+4)/2=7/2 by norm_num,Nat.sub_zero] at E
  have T:=MellinOddKKFifthRadialChargeThreeEdgeK5.actual j H
  rw [E] at T
  have P:head₀ 3 0 (2*j)≠0:=(MellinOddKKFiniteWardWindow.head_pos (by norm_num:1<(3:ℚ)) 0 (2*j)).ne'
  exact mul_left_cancel₀ P T

theorem direct_exact (j k:ℕ) (K:k≤5) (J:k≤j):
    direct (7/2) (2*j) 5 (2*(j-k))=W (2*j:ℕ) k:=by
  interval_cases k
  · exact regular0 j
  · by_cases H:5≤j
    · exact MellinOddKKFifthRadialChargeThreeInteriorWaves.direct1 j H
    · have T:j≤4:=by omega
      interval_cases j
      · rw [MellinOddKKFifthRadialChargeThreeClippedJ2K1.exact]
        norm_num [W,MellinOddKKFifthRadialChargeThreeInteriorWaves.W1]
      · rw [MellinOddKKFifthRadialChargeThreeClippedJ4K1.exact]
        norm_num [W,MellinOddKKFifthRadialChargeThreeInteriorWaves.W1]
      · rw [MellinOddKKFifthRadialChargeThreeClippedJ6K1.exact]
        norm_num [W,MellinOddKKFifthRadialChargeThreeInteriorWaves.W1]
      · rw [MellinOddKKFifthRadialChargeThreeClippedJ8K1.exact]
        norm_num [W,MellinOddKKFifthRadialChargeThreeInteriorWaves.W1]
  · by_cases H:5≤j
    · exact MellinOddKKFifthRadialChargeThreeInteriorWaves.direct2 j H
    · have T:j≤4:=by omega
      interval_cases j
      · rw [MellinOddKKFifthRadialChargeThreeClippedJ4K2.exact]
        norm_num [W,MellinOddKKFifthRadialChargeThreeInteriorWaves.W2]
      · rw [MellinOddKKFifthRadialChargeThreeClippedJ6K2.exact]
        norm_num [W,MellinOddKKFifthRadialChargeThreeInteriorWaves.W2]
      · rw [MellinOddKKFifthRadialChargeThreeClippedJ8K2.exact]
        norm_num [W,MellinOddKKFifthRadialChargeThreeInteriorWaves.W2]
  · by_cases H:5≤j
    · exact regular3 j H
    · have T:j≤4:=by omega
      interval_cases j
      · rw [MellinOddKKFifthRadialChargeThreeClippedJ6K3.exact]
        norm_num [W,MellinOddKKFifthRadialChargeThreeEdgeK3.W]
      · rw [MellinOddKKFifthRadialChargeThreeClippedJ8K3.exact]
        norm_num [W,MellinOddKKFifthRadialChargeThreeEdgeK3.W]
  · by_cases H:5≤j
    · exact regular4 j H
    · have T:j≤4:=by omega
      interval_cases j
      · rw [MellinOddKKFifthRadialChargeThreeClippedJ8K4.exact]
        norm_num [W,MellinOddKKFifthRadialChargeThreeEdgeK4.W]
  · by_cases H:5≤j
    · exact regular5 j H
    · omega

theorem actual (p i j k:ℕ) (hp:1<(p:ℚ)) (A:a₀ p+i=(7/2:ℚ)) (K:k≤5) (J:k≤j):
    transfer p i (2*j) 5 (2*(j-k))=head₀ p i (2*j)*W (2*j:ℕ) k:=by
  rw [MellinOddKKPrunedShellPhysicalTransfer.actual_in_band p i j 5 _ hp (by omega),
    A,direct_exact j k K J]

#print axioms actual
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreeAllWaves
