import AdS4CFT3.MellinOddKKFourthRadialChargeFiveInteriorWaves
import AdS4CFT3.MellinOddKKFourthRadialChargeFiveEdgeK0
import AdS4CFT3.MellinOddKKFourthRadialChargeFiveEdgeK2
import AdS4CFT3.MellinOddKKFourthRadialChargeFiveEdgeK3
import AdS4CFT3.MellinOddKKFourthRadialChargeFiveEdgeK4
import AdS4CFT3.MellinOddKKFourthRadialChargeFiveClippedJ2K1
import AdS4CFT3.MellinOddKKFourthRadialChargeFiveClippedJ4K1
import AdS4CFT3.MellinOddKKFourthRadialChargeFiveClippedJ4K2
import AdS4CFT3.MellinOddKKFourthRadialChargeFiveClippedJ6K1
import AdS4CFT3.MellinOddKKFourthRadialChargeFiveClippedJ6K2
import AdS4CFT3.MellinOddKKFourthRadialChargeFiveClippedJ6K3
/-!
# Complete genuine charge-5, depth-4 normalized wave family

Every allowed even target at the fixed inward depth uses its
actual regular all-spin expression or the independently evaluated
original clipped physical support. The normalized direct projection
also transports to other charge/radial labels with the same
absolute angular parameter, without assuming the same CFT head.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeFiveAllWaves
open MellinOddKKPrunedShellPhysicalTransfer (direct)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKChargeReadout (head₀ a₀)
noncomputable section

def W (J:ℚ):ℕ→ℚ
  | 0=>MellinOddKKFourthRadialChargeFiveEdgeK0.W J
  | 1=>MellinOddKKFourthRadialChargeFiveInteriorWaves.W1 J
  | 2=>MellinOddKKFourthRadialChargeFiveEdgeK2.W J
  | 3=>MellinOddKKFourthRadialChargeFiveEdgeK3.W J
  | 4=>MellinOddKKFourthRadialChargeFiveEdgeK4.W J
  | _=>0

theorem regular0 (j:ℕ):
    direct (9/2) (2*j) 4 (2*(j-0))=W (2*j:ℕ) 0:=by
  have E:=MellinOddKKPrunedShellPhysicalTransfer.actual_in_band 5 0 j 4 (2*(j-0)) (by norm_num) (by omega)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,add_zero,a₀,show ((5:ℚ)+4)/2=9/2 by norm_num,Nat.sub_zero] at E
  have T:=MellinOddKKFourthRadialChargeFiveEdgeK0.actual j
  rw [E] at T
  have P:head₀ 5 0 (2*j)≠0:=(MellinOddKKFiniteWardWindow.head_pos (by norm_num:1<(5:ℚ)) 0 (2*j)).ne'
  exact mul_left_cancel₀ P T

theorem regular2 (j:ℕ) (H:4≤j):
    direct (9/2) (2*j) 4 (2*(j-2))=W (2*j:ℕ) 2:=by
  have E:=MellinOddKKPrunedShellPhysicalTransfer.actual_in_band 5 0 j 4 (2*(j-2)) (by norm_num) (by omega)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,add_zero,a₀,show ((5:ℚ)+4)/2=9/2 by norm_num,Nat.sub_zero] at E
  have T:=MellinOddKKFourthRadialChargeFiveEdgeK2.actual j H
  rw [E] at T
  have P:head₀ 5 0 (2*j)≠0:=(MellinOddKKFiniteWardWindow.head_pos (by norm_num:1<(5:ℚ)) 0 (2*j)).ne'
  exact mul_left_cancel₀ P T

theorem regular3 (j:ℕ) (H:4≤j):
    direct (9/2) (2*j) 4 (2*(j-3))=W (2*j:ℕ) 3:=by
  have E:=MellinOddKKPrunedShellPhysicalTransfer.actual_in_band 5 0 j 4 (2*(j-3)) (by norm_num) (by omega)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,add_zero,a₀,show ((5:ℚ)+4)/2=9/2 by norm_num,Nat.sub_zero] at E
  have T:=MellinOddKKFourthRadialChargeFiveEdgeK3.actual j H
  rw [E] at T
  have P:head₀ 5 0 (2*j)≠0:=(MellinOddKKFiniteWardWindow.head_pos (by norm_num:1<(5:ℚ)) 0 (2*j)).ne'
  exact mul_left_cancel₀ P T

theorem regular4 (j:ℕ) (H:4≤j):
    direct (9/2) (2*j) 4 (2*(j-4))=W (2*j:ℕ) 4:=by
  have E:=MellinOddKKPrunedShellPhysicalTransfer.actual_in_band 5 0 j 4 (2*(j-4)) (by norm_num) (by omega)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,add_zero,a₀,show ((5:ℚ)+4)/2=9/2 by norm_num,Nat.sub_zero] at E
  have T:=MellinOddKKFourthRadialChargeFiveEdgeK4.actual j H
  rw [E] at T
  have P:head₀ 5 0 (2*j)≠0:=(MellinOddKKFiniteWardWindow.head_pos (by norm_num:1<(5:ℚ)) 0 (2*j)).ne'
  exact mul_left_cancel₀ P T

theorem direct_exact (j k:ℕ) (K:k≤4) (J:k≤j):
    direct (9/2) (2*j) 4 (2*(j-k))=W (2*j:ℕ) k:=by
  interval_cases k
  · exact regular0 j
  · by_cases H:4≤j
    · exact MellinOddKKFourthRadialChargeFiveInteriorWaves.direct1 j H
    · have T:j≤3:=by omega
      interval_cases j
      · rw [MellinOddKKFourthRadialChargeFiveClippedJ2K1.exact]
        norm_num [W,MellinOddKKFourthRadialChargeFiveInteriorWaves.W1]
      · rw [MellinOddKKFourthRadialChargeFiveClippedJ4K1.exact]
        norm_num [W,MellinOddKKFourthRadialChargeFiveInteriorWaves.W1]
      · rw [MellinOddKKFourthRadialChargeFiveClippedJ6K1.exact]
        norm_num [W,MellinOddKKFourthRadialChargeFiveInteriorWaves.W1]
  · by_cases H:4≤j
    · exact regular2 j H
    · have T:j≤3:=by omega
      interval_cases j
      · rw [MellinOddKKFourthRadialChargeFiveClippedJ4K2.exact]
        norm_num [W,MellinOddKKFourthRadialChargeFiveEdgeK2.W]
      · rw [MellinOddKKFourthRadialChargeFiveClippedJ6K2.exact]
        norm_num [W,MellinOddKKFourthRadialChargeFiveEdgeK2.W]
  · by_cases H:4≤j
    · exact regular3 j H
    · have T:j≤3:=by omega
      interval_cases j
      · rw [MellinOddKKFourthRadialChargeFiveClippedJ6K3.exact]
        norm_num [W,MellinOddKKFourthRadialChargeFiveEdgeK3.W]
  · by_cases H:4≤j
    · exact regular4 j H
    · omega

theorem actual (p i j k:ℕ) (hp:1<(p:ℚ)) (A:a₀ p+i=(9/2:ℚ)) (K:k≤4) (J:k≤j):
    transfer p i (2*j) 4 (2*(j-k))=head₀ p i (2*j)*W (2*j:ℕ) k:=by
  rw [MellinOddKKPrunedShellPhysicalTransfer.actual_in_band p i j 4 _ hp (by omega),
    A,direct_exact j k K J]

#print axioms actual
end
end AdS4CFT3.MellinOddKKFourthRadialChargeFiveAllWaves
