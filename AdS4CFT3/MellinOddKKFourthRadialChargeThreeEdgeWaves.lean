import AdS4CFT3.MellinOddKKSameSpinClosedAllDepth
import AdS4CFT3.MellinOddKKNearLowestWaveClosedAllDepth
import AdS4CFT3.MellinOddKKLowestWaveClosedAllDepth
import AdS4CFT3.MellinOddKKFourthRadialMarkedData
/-!
# Fourth-depth same-spin, next-lowest and lowest true p3 waves

Three of the five physical fourth-depth transfers follow
from the established all-depth exact formulas. The remaining
intermediate waves k=1,2 require the new independent finite
inverse calculation. Only the same-spin formula is unclipped
without a lower spin condition.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeThreeEdgeWaves
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKChargeReadout (head₀ a₀)
open MellinOddKKRationalPhysicalProjection (transfer)
noncomputable section

def W0 (J:ℚ):ℚ:=
  (J+8)*(J+9)*(J+10)*(J+11)*(J+12)*(J+13)*(2*J+7)^2*(2*J+9)^2*(2*J+11)^2*(2*J+13)/
    (25165824*(J+3)*(J+4)^2*(J+5)^2*(J+6)*(2*J+15)*(2*J+17)*(2*J+19))

def W3 (J:ℚ):ℚ:=
  -(J-5)*(J-4)*(J-3)*(J-2)*(J-1)*(J+6)*(J+7)*(28*J^2+112*J+13)/
    (168*(J+4)*(2*J-5)*(2*J-3)*(2*J-1)*(2*J+13))

def W4 (J:ℚ):ℚ:=2*J*(J-7)*(J-6)*(J-5)*(J-4)*(J-3)*(J-2)*(J-1)/
  (3*(2*J-7)*(2*J-5)*(2*J-3)*(2*J-1))

theorem falling8 (J:ℕ) (H:8≤J):
    (J.descFactorial 8:ℚ)=(J:ℚ)*(J-1)*(J-2)*(J-3)*(J-4)*(J-5)*(J-6)*(J-7):=by
  rw [Nat.descFactorial_eq_prod_range,Nat.cast_prod]
  simp only [prod_range_succ,prod_range_zero,
    Nat.cast_sub (by omega:0≤J),Nat.cast_sub (by omega:1≤J),
    Nat.cast_sub (by omega:2≤J),Nat.cast_sub (by omega:3≤J),Nat.cast_sub (by omega:4≤J),
    Nat.cast_sub (by omega:5≤J),Nat.cast_sub (by omega:6≤J),Nat.cast_sub (by omega:7≤J)]
  norm_num <;> ring

theorem same (J:ℕ):MellinOddKKSameSpinClosedAllDepth.closed (7/2) J 4=W0 J:=by
  let x:ℚ:=J
  let C:ℚ:=(x+6)*(x+7)*(2*x+13)/256
  let N:ℚ:=(x+8)*(x+9)*(x+10)*(x+11)*(x+12)*(x+13)*(2*x+7)^2*(2*x+9)^2*(2*x+11)^2*(2*x+13)
  let D:ℚ:=25165824*(x+3)*(x+4)^2*(x+5)^2*(x+6)*(2*x+15)*(2*x+17)*(2*x+19)
  have P:C≠0:=by unfold C x;positivity
  have E:poch (7/2+x) 4^2*poch (2*(7/2)+x-1) 8=N*C:=by
    unfold N C
    norm_num [poch]
    ring
  unfold MellinOddKKSameSpinClosedAllDepth.closed W0
  change (poch (7/2+x) 4^2*poch (2*(7/2)+x-1) 8)/
    (16^4*((4:ℕ).factorial:ℚ)*poch (7/2+x-1/2) 4*poch (7/2+x+1/2) 4*
      poch (2*(7/2)+x-1/2) 4)=N/D
  have G:16^4*((4:ℕ).factorial:ℚ)*poch (7/2+x-1/2) 4*poch (7/2+x+1/2) 4*
      poch (2*(7/2)+x-1/2) 4=D*C:=by
    unfold D C
    norm_num [poch,Nat.factorial]
    ring
  rw [E,G,mul_div_mul_right _ _ P]

theorem low (J:ℕ) (H:8≤J):MellinOddKKLowestWaveClosedAllDepth.lowest J 4=W4 J:=by
  unfold MellinOddKKLowestWaveClosedAllDepth.lowest W4
  rw [falling8 J H]
  norm_num [poch,Nat.factorial]
  have HJ:(8:ℚ)≤J:=by exact_mod_cast H
  field_simp (disch:=first | positivity | linarith) <;> ring

theorem near (J:ℕ) (H:8≤J):MellinOddKKNearLowestWaveClosedAllDepth.wave (7/2) J 3=W3 J:=by
  unfold MellinOddKKNearLowestWaveClosedAllDepth.wave MellinOddKKLowestWaveShellBalance.common
    MellinOddKKNearLowestShellWeight.common MellinOddKKNearLowestWeightedRadialSum.closed
    MellinOddKKNearLowestWeightedRadialSum.balanced MellinOddKKNearLowestWeightedRadialSum.shifted
    MellinOddKKLowestWaveBalancedRadialSum.parameter MellinOddKKPhysicalContiguousRadialRatio.shiftedRatio
    MellinOddKKPhysicalContiguousRadialRatio.baseRatio MellinOddKKPhysicalContiguousRadialRatio.tailRatio W3
  rw [show 3+1=4 by decide,falling8 J H]
  norm_num [poch,Nat.factorial]
  have HJ:(8:ℚ)≤J:=by exact_mod_cast H
  field_simp (disch:=first | positivity | linarith) <;> ring

theorem actualSame (j:ℕ):transfer 3 0 (2*j) 4 (2*j)=head₀ 3 0 (2*j)*W0 (2*j:ℕ):=by
  have E:=MellinOddKKSameSpinClosedAllDepth.actual 3 0 j 4 (by norm_num)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,add_zero,a₀,show ((3:ℚ)+4)/2=7/2 by norm_num] at E
  rw [E,same]

theorem actualLow (j:ℕ) (H:4≤j):transfer 3 0 (2*j) 4 (2*(j-4))=head₀ 3 0 (2*j)*W4 (2*j:ℕ):=by
  have E:=MellinOddKKLowestWaveClosedAllDepth.actual 3 0 j 4 (by norm_num) H
  norm_num only [Nat.cast_ofNat] at E
  rw [E,low (2*j) (by omega)]

theorem actualNear (j:ℕ) (H:4≤j):transfer 3 0 (2*j) 4 (2*(j-3))=head₀ 3 0 (2*j)*W3 (2*j:ℕ):=by
  have E:=MellinOddKKNearLowestWaveClosedAllDepth.actual 3 0 j 3 (by norm_num) H
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,add_zero,a₀,show ((3:ℚ)+4)/2=7/2 by norm_num] at E
  rw [E,near (2*j) (by omega)]

#print axioms actualSame
#print axioms actualLow
#print axioms actualNear
end
end AdS4CFT3.MellinOddKKFourthRadialChargeThreeEdgeWaves
