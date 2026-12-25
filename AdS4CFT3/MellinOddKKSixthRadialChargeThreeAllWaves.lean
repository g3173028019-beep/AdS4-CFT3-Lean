import AdS4CFT3.MellinOddKKSixthRadialChargeThreeInteriorWaves
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeEdgeK0
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeEdgeK4
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeEdgeK5
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeEdgeK6
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ2K1
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ4K1
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ4K2
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ6K1
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ6K2
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ6K3
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ8K1
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ8K2
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ8K3
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ8K4
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ10K1
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ10K2
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ10K3
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ10K4
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ10K5
/-!
# Complete genuine charge-3, depth-6 normalized wave family

Every allowed even target at the fixed inward depth uses its
actual regular all-spin expression or the independently evaluated
original clipped physical support. The normalized direct projection
also transports to other charge/radial labels with the same
absolute angular parameter, without assuming the same CFT head.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeAllWaves
open MellinOddKKPrunedShellPhysicalTransfer (direct)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKChargeReadout (head₀ a₀)
noncomputable section

def W (J:ℚ):ℕ→ℚ
  | 0=>MellinOddKKSixthRadialChargeThreeEdgeK0.W J
  | 1=>MellinOddKKSixthRadialChargeThreeInteriorWaves.W1 J
  | 2=>MellinOddKKSixthRadialChargeThreeInteriorWaves.W2 J
  | 3=>MellinOddKKSixthRadialChargeThreeInteriorWaves.W3 J
  | 4=>MellinOddKKSixthRadialChargeThreeEdgeK4.W J
  | 5=>MellinOddKKSixthRadialChargeThreeEdgeK5.W J
  | 6=>MellinOddKKSixthRadialChargeThreeEdgeK6.W J
  | _=>0

theorem regular0 (j:ℕ):
    direct (7/2) (2*j) 6 (2*(j-0))=W (2*j:ℕ) 0:=by
  have E:=MellinOddKKPrunedShellPhysicalTransfer.actual_in_band 3 0 j 6 (2*(j-0)) (by norm_num) (by omega)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,add_zero,a₀,show ((3:ℚ)+4)/2=7/2 by norm_num,Nat.sub_zero] at E
  have T:=MellinOddKKSixthRadialChargeThreeEdgeK0.actual j
  rw [E] at T
  have P:head₀ 3 0 (2*j)≠0:=(MellinOddKKFiniteWardWindow.head_pos (by norm_num:1<(3:ℚ)) 0 (2*j)).ne'
  exact mul_left_cancel₀ P T

theorem regular4 (j:ℕ) (H:6≤j):
    direct (7/2) (2*j) 6 (2*(j-4))=W (2*j:ℕ) 4:=by
  have E:=MellinOddKKPrunedShellPhysicalTransfer.actual_in_band 3 0 j 6 (2*(j-4)) (by norm_num) (by omega)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,add_zero,a₀,show ((3:ℚ)+4)/2=7/2 by norm_num,Nat.sub_zero] at E
  have T:=MellinOddKKSixthRadialChargeThreeEdgeK4.actual j H
  rw [E] at T
  have P:head₀ 3 0 (2*j)≠0:=(MellinOddKKFiniteWardWindow.head_pos (by norm_num:1<(3:ℚ)) 0 (2*j)).ne'
  exact mul_left_cancel₀ P T

theorem regular5 (j:ℕ) (H:6≤j):
    direct (7/2) (2*j) 6 (2*(j-5))=W (2*j:ℕ) 5:=by
  have E:=MellinOddKKPrunedShellPhysicalTransfer.actual_in_band 3 0 j 6 (2*(j-5)) (by norm_num) (by omega)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,add_zero,a₀,show ((3:ℚ)+4)/2=7/2 by norm_num,Nat.sub_zero] at E
  have T:=MellinOddKKSixthRadialChargeThreeEdgeK5.actual j H
  rw [E] at T
  have P:head₀ 3 0 (2*j)≠0:=(MellinOddKKFiniteWardWindow.head_pos (by norm_num:1<(3:ℚ)) 0 (2*j)).ne'
  exact mul_left_cancel₀ P T

theorem regular6 (j:ℕ) (H:6≤j):
    direct (7/2) (2*j) 6 (2*(j-6))=W (2*j:ℕ) 6:=by
  have E:=MellinOddKKPrunedShellPhysicalTransfer.actual_in_band 3 0 j 6 (2*(j-6)) (by norm_num) (by omega)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,add_zero,a₀,show ((3:ℚ)+4)/2=7/2 by norm_num,Nat.sub_zero] at E
  have T:=MellinOddKKSixthRadialChargeThreeEdgeK6.actual j H
  rw [E] at T
  have P:head₀ 3 0 (2*j)≠0:=(MellinOddKKFiniteWardWindow.head_pos (by norm_num:1<(3:ℚ)) 0 (2*j)).ne'
  exact mul_left_cancel₀ P T

theorem direct_exact (j k:ℕ) (K:k≤6) (J:k≤j):
    direct (7/2) (2*j) 6 (2*(j-k))=W (2*j:ℕ) k:=by
  interval_cases k
  · exact regular0 j
  · by_cases H:6≤j
    · exact MellinOddKKSixthRadialChargeThreeInteriorWaves.direct1 j H
    · have T:j≤5:=by omega
      interval_cases j
      · rw [MellinOddKKSixthRadialChargeThreeClippedJ2K1.exact]
        norm_num [W,MellinOddKKSixthRadialChargeThreeInteriorWaves.W1]
      · rw [MellinOddKKSixthRadialChargeThreeClippedJ4K1.exact]
        norm_num [W,MellinOddKKSixthRadialChargeThreeInteriorWaves.W1]
      · rw [MellinOddKKSixthRadialChargeThreeClippedJ6K1.exact]
        norm_num [W,MellinOddKKSixthRadialChargeThreeInteriorWaves.W1]
      · rw [MellinOddKKSixthRadialChargeThreeClippedJ8K1.exact]
        norm_num [W,MellinOddKKSixthRadialChargeThreeInteriorWaves.W1]
      · rw [MellinOddKKSixthRadialChargeThreeClippedJ10K1.exact]
        norm_num [W,MellinOddKKSixthRadialChargeThreeInteriorWaves.W1]
  · by_cases H:6≤j
    · exact MellinOddKKSixthRadialChargeThreeInteriorWaves.direct2 j H
    · have T:j≤5:=by omega
      interval_cases j
      · rw [MellinOddKKSixthRadialChargeThreeClippedJ4K2.exact]
        norm_num [W,MellinOddKKSixthRadialChargeThreeInteriorWaves.W2]
      · rw [MellinOddKKSixthRadialChargeThreeClippedJ6K2.exact]
        norm_num [W,MellinOddKKSixthRadialChargeThreeInteriorWaves.W2]
      · rw [MellinOddKKSixthRadialChargeThreeClippedJ8K2.exact]
        norm_num [W,MellinOddKKSixthRadialChargeThreeInteriorWaves.W2]
      · rw [MellinOddKKSixthRadialChargeThreeClippedJ10K2.exact]
        norm_num [W,MellinOddKKSixthRadialChargeThreeInteriorWaves.W2]
  · by_cases H:6≤j
    · exact MellinOddKKSixthRadialChargeThreeInteriorWaves.direct3 j H
    · have T:j≤5:=by omega
      interval_cases j
      · rw [MellinOddKKSixthRadialChargeThreeClippedJ6K3.exact]
        norm_num [W,MellinOddKKSixthRadialChargeThreeInteriorWaves.W3]
      · rw [MellinOddKKSixthRadialChargeThreeClippedJ8K3.exact]
        norm_num [W,MellinOddKKSixthRadialChargeThreeInteriorWaves.W3]
      · rw [MellinOddKKSixthRadialChargeThreeClippedJ10K3.exact]
        norm_num [W,MellinOddKKSixthRadialChargeThreeInteriorWaves.W3]
  · by_cases H:6≤j
    · exact regular4 j H
    · have T:j≤5:=by omega
      interval_cases j
      · rw [MellinOddKKSixthRadialChargeThreeClippedJ8K4.exact]
        norm_num [W,MellinOddKKSixthRadialChargeThreeEdgeK4.W]
      · rw [MellinOddKKSixthRadialChargeThreeClippedJ10K4.exact]
        norm_num [W,MellinOddKKSixthRadialChargeThreeEdgeK4.W]
  · by_cases H:6≤j
    · exact regular5 j H
    · have T:j≤5:=by omega
      interval_cases j
      · rw [MellinOddKKSixthRadialChargeThreeClippedJ10K5.exact]
        norm_num [W,MellinOddKKSixthRadialChargeThreeEdgeK5.W]
  · by_cases H:6≤j
    · exact regular6 j H
    · omega

theorem actual (p i j k:ℕ) (hp:1<(p:ℚ)) (A:a₀ p+i=(7/2:ℚ)) (K:k≤6) (J:k≤j):
    transfer p i (2*j) 6 (2*(j-k))=head₀ p i (2*j)*W (2*j:ℕ) k:=by
  rw [MellinOddKKPrunedShellPhysicalTransfer.actual_in_band p i j 6 _ hp (by omega),
    A,direct_exact j k K J]

#print axioms actual
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeAllWaves
