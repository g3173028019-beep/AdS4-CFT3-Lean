import AdS4CFT3.MellinOddKKSameSpinClosedAllDepth
import AdS4CFT3.MellinOddKKFourthRadialChargeThreeShellCommon
/-!
# Exact same-spin wave, p=7, original depth 4

Use the general original physical all-depth formula and specialize
its finite products to this charge and depth. All regular spins are
covered by the exact wave formula; the same-spin wave also applies
to the clipped regime.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeSevenEdgeK0
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKChargeReadout (head₀ a₀)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKFourthRadialChargeThreeShellCommon (desc_cast)
noncomputable section

def W (J:ℚ):ℚ:=(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 11)^2*(2*J + 13)^2*(2*J + 15)^2*(2*J + 17)^2/(25165824*(J + 5)*(J + 6)^2*(J + 7)^2*(J + 8)^2*(J + 9)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27))

theorem specialized (J:ℕ):MellinOddKKSameSpinClosedAllDepth.closed (11/2) J 4=W J:=by
  let x:ℚ:=J
  let C:ℚ:=1/256
  let N:ℚ:=(x + 10)*(x + 11)*(x + 12)*(x + 13)*(x + 14)*(x + 15)*(x + 16)*(x + 17)*(2*x + 11)^2*(2*x + 13)^2*(2*x + 15)^2*(2*x + 17)^2
  let D:ℚ:=25165824*(x + 5)*(x + 6)^2*(x + 7)^2*(x + 8)^2*(x + 9)*(2*x + 21)*(2*x + 23)*(2*x + 25)*(2*x + 27)
  have P:C≠0:=by unfold C;norm_num
  have E:poch (11/2+x) 4^2*poch (2*(11/2)+x-1) 8=N*C:=by
    unfold N C
    norm_num [poch]
    ring
  unfold MellinOddKKSameSpinClosedAllDepth.closed W
  change _=N/D
  have G:16^4*((4:ℕ).factorial:ℚ)*poch (11/2+x-1/2) 4*poch (11/2+x+1/2) 4*
      poch (2*(11/2)+x-1/2) 4=D*C:=by
    unfold D C
    norm_num [poch,Nat.factorial]
    ring
  change (poch (11/2+x) 4^2*poch (2*(11/2)+x-1) 8)/
      (16^4*((4:ℕ).factorial:ℚ)*poch (11/2+x-1/2) 4*poch (11/2+x+1/2) 4*
        poch (2*(11/2)+x-1/2) 4)=N/D
  rw [E,G,mul_div_mul_right _ _ P]

theorem actual (j:ℕ):transfer 7 0 (2*j) 4 (2*j)=head₀ 7 0 (2*j)*W (2*j:ℕ):=by
  have E:=MellinOddKKSameSpinClosedAllDepth.actual 7 0 j 4 (by norm_num)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,add_zero,a₀,show ((7:ℚ)+4)/2=11/2 by norm_num] at E
  rw [E,specialized]

#print axioms actual
end
end AdS4CFT3.MellinOddKKFourthRadialChargeSevenEdgeK0
