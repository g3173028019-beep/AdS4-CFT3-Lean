import AdS4CFT3.MellinOddKKSameSpinClosedAllDepth
import AdS4CFT3.MellinOddKKFourthRadialChargeThreeShellCommon
/-!
# Exact same-spin wave, p=5, original depth 5

Use the general original physical all-depth formula and specialize
its finite products to this charge and depth. All regular spins are
covered by the exact wave formula; the same-spin wave also applies
to the clipped regime.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeFiveEdgeK0
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKChargeReadout (head₀ a₀)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKFourthRadialChargeThreeShellCommon (desc_cast)
noncomputable section

def W (J:ℚ):ℚ:=(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 9)^2*(2*J + 11)^2*(2*J + 13)^2*(2*J + 15)^2*(2*J + 17)/(4026531840*(J + 4)*(J + 5)^2*(J + 6)^2*(J + 7)^2*(J + 8)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25))

theorem specialized (J:ℕ):MellinOddKKSameSpinClosedAllDepth.closed (9/2) J 5=W J:=by
  let x:ℚ:=J
  let C:ℚ:=(x + 8)*(x + 9)*(2*x + 17)/1024
  let N:ℚ:=(x + 10)*(x + 11)*(x + 12)*(x + 13)*(x + 14)*(x + 15)*(x + 16)*(x + 17)*(2*x + 9)^2*(2*x + 11)^2*(2*x + 13)^2*(2*x + 15)^2*(2*x + 17)
  let D:ℚ:=4026531840*(x + 4)*(x + 5)^2*(x + 6)^2*(x + 7)^2*(x + 8)*(2*x + 19)*(2*x + 21)*(2*x + 23)*(2*x + 25)
  have P:C≠0:=by unfold C x;positivity
  have E:poch (9/2+x) 5^2*poch (2*(9/2)+x-1) 10=N*C:=by
    unfold N C
    norm_num [poch]
    ring
  unfold MellinOddKKSameSpinClosedAllDepth.closed W
  change _=N/D
  have G:16^5*((5:ℕ).factorial:ℚ)*poch (9/2+x-1/2) 5*poch (9/2+x+1/2) 5*
      poch (2*(9/2)+x-1/2) 5=D*C:=by
    unfold D C
    norm_num [poch,Nat.factorial]
    ring
  change (poch (9/2+x) 5^2*poch (2*(9/2)+x-1) 10)/
      (16^5*((5:ℕ).factorial:ℚ)*poch (9/2+x-1/2) 5*poch (9/2+x+1/2) 5*
        poch (2*(9/2)+x-1/2) 5)=N/D
  rw [E,G,mul_div_mul_right _ _ P]

theorem actual (j:ℕ):transfer 5 0 (2*j) 5 (2*j)=head₀ 5 0 (2*j)*W (2*j:ℕ):=by
  have E:=MellinOddKKSameSpinClosedAllDepth.actual 5 0 j 5 (by norm_num)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,add_zero,a₀,show ((5:ℚ)+4)/2=9/2 by norm_num] at E
  rw [E,specialized]

#print axioms actual
end
end AdS4CFT3.MellinOddKKFifthRadialChargeFiveEdgeK0
