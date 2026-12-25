import AdS4CFT3.MellinOddRRAllOddThirdTreeNormRatios
import AdS4CFT3.MellinOddRRAllOddChargeThreeSecondTree
/-!
# Actual three-charge, all-spin τ11 Einstein-square tree ratio

The independently measured mixed tree vertices are p=3
at q=2, p=5 at q=1 and p=7 at q=0. Their squared
weights divided by the true spinning free norms give
an exact relative degree-eight polynomial. This result
contains no RR source-derived coefficient.
-/
namespace AdS4CFT3.MellinOddRRAllOddThirdTreeRatio
open Finset
open MellinOddRRAllOddTreeCut (prediction vertex)
open MellinOddRRAllOddThirdTreeNormRatios (L₇ N₀ N₁ N₂ gravity2)
open MellinOddRRAllOddTreeNormRatios (gravity0 gravity1 L)
open MellinOddRRAllOddChargeThreeSecondTree (gain)
open MellinOddKKFirstRadialPublishedFactor (published)
open MellinOddKKFiniteTwistCutFrame (gravity)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKSpinningFreeNorm (spin)
noncomputable section

def poly (J:ℚ):ℚ:=9*J^8+360*J^7+7180*J^6+89400*J^5+735257*J^4+
  4005140*J^3+13435470*J^2+23097700*J+14815434

def ratio (J:ℚ):ℚ:=352*(J+5)*poly J/
  (15*(J+2)^2*(J+3)^2*(J+7)*(J+8)*(J+9)*(2*J+15)*(2*J+17))

theorem coefficients {J:ℚ} (H:0≤J):
    (gain J)^2/N₀ J+(625/9)*(L J*published J 5)^2/N₁ J+
      (240100/81)*(L₇ J)^2/N₂ J=ratio J:=by
  unfold gain MellinOddRRAllOddChargeThreeSecondTree.quartic N₀ N₁ N₂ L₇ L published ratio poly
  simp only [div_eq_mul_inv,mul_inv_rev,mul_pow]
  field_simp (disch:=positivity)
  ring_nf
  all_goals (field_simp (disch:=positivity) <;> ring)

theorem pred2 (l:ℕ):prediction 2 l=
    2*((gravity 0*spectrum 3 2 l)^2/spin 2 0 (2*l)+
      (gravity 1*spectrum 5 1 l)^2/spin 2 1 (2*l)+
      (gravity 2*spectrum 7 0 l)^2/spin 2 2 (2*l)):=by
  unfold prediction vertex
  norm_num only [sum_range_succ,sum_range_zero,zero_add]

theorem first5 (l:ℕ):spectrum 5 1 l=spectrum 5 0 l*published (2*l:ℕ) 5:=by
  have H:=MellinOddKKAllSpinFirstInward.actual 5 l (by norm_num)
  norm_num only [Nat.cast_ofNat] at H
  exact H

theorem actual (l:ℕ):prediction 2 l=prediction 0 l*ratio (2*l:ℕ):=by
  rw [pred2,MellinOddRRAllOddTreeCut.zero,
    MellinOddRRAllOddChargeThreeSecondTree.actual,first5,
    MellinOddRRAllOddTreeNormRatios.leading_actual,MellinOddRRAllOddThirdTreeNormRatios.leading_actual,
    gravity0,gravity1,gravity2,MellinOddRRAllOddThirdTreeNormRatios.spin20,
    MellinOddRRAllOddThirdTreeNormRatios.spin21,MellinOddRRAllOddThirdTreeNormRatios.spin22]
  have H:=coefficients (J:=((2*l:ℕ):ℚ)) (by positivity)
  have E:2*(((-576:ℚ)*(spectrum 3 0 l*gain (2*l:ℕ)))^2/
      (spin 0 0 (2*l)*N₀ (2*l:ℕ))+
      (4800*(spectrum 3 0 l*L (2*l:ℕ)*published (2*l:ℕ) 5))^2/(spin 0 0 (2*l)*N₁ (2*l:ℕ))+
      ((-31360:ℚ)*(spectrum 3 0 l*L₇ (2*l:ℕ)))^2/(spin 0 0 (2*l)*N₂ (2*l:ℕ)))=
      (2*((-576:ℚ)*spectrum 3 0 l)^2/spin 0 0 (2*l))*
      ((gain (2*l:ℕ))^2/N₀ (2*l:ℕ)+(625/9)*(L (2*l:ℕ)*published (2*l:ℕ) 5)^2/N₁ (2*l:ℕ)+
        (240100/81)*(L₇ (2*l:ℕ))^2/N₂ (2*l:ℕ)):=by
    simp only [div_eq_mul_inv,mul_inv_rev,mul_pow]
    ring
  rw [E,H]

#print axioms actual
end
end AdS4CFT3.MellinOddRRAllOddThirdTreeRatio
