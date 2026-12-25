import AdS4CFT3.MellinOddKKFirstRadialSpinTransfer
import AdS4CFT3.MellinOddKKSixthTriangle
/-!
# Six rational weights collapse to the same-spin radial transfer
This is an equality of the proposed Barnes–Mack table expressions.
Turning it into a statement about measured primary data is separated
into the module attaching the completed sixth-diagonal first radial
source, so the bounded spin range is visible.
-/
namespace AdS4CFT3.MellinOddKKFirstRadialTransferTable
open MellinOddKKSixthTriangle (table)
open MellinOddKKFirstRadialSpinTransfer (transfer)
theorem factor {p:ℚ} (hp:1<p) {l:ℕ} (small:l≤5) :
    table p 1 l=transfer (2*(l:ℚ)) p*table p 0 l := by
  have pos:0<p:=by linarith
  rcases l with _|_|_|_|_|_|l
  · change 2*(p-1)*(p+2)*(3*p+10)/(3*(p+1)*(2*p+7)) = transfer _ p * (1)
    norm_num [transfer] <;> field_simp (disch:=positivity) <;> ring
  · change 16*(p-1)*(p+2)^2*(p+4)*(7*p+38)/(21*(p+1)*(p+3)*(p+5)*(2*p+11)) = transfer _ p * (8*p*(p+2)/(3*(p+1)*(p+3)))
    norm_num [transfer] <;> field_simp (disch:=positivity) <;> ring
  · change 256*(p-1)*(p+2)^2*(p+4)*(p+6)*(p+8)*(11*p+82)/ (385*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(2*p+15)) = transfer _ p * (128*p*(p+2)*(p+4)*(p+6)/(35*(p+1)*(p+3)*(p+5)*(p+7)))
    norm_num [transfer] <;> field_simp (disch:=positivity) <;> ring
  · change 2048*(p-1)*(p+2)^2*(p+4)*(p+6)*(p+8)*(p+10)*(p+12)*(15*p+142)/ (3465*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)*(p+13)*(2*p+19)) = transfer _ p * (1024*p*(p+2)*(p+4)*(p+6)*(p+8)*(p+10) / (231*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)))
    norm_num [transfer] <;> field_simp (disch:=positivity) <;> ring
  · change 65536*(p-1)*(p+2)^2*(p+4)*(p+6)*(p+8)*(p+10)*(p+12)*(p+14)*(p+16)*(19*p+218)/(122265*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)*(p+13)*(p+15)*(p+17)*(2*p+23)) = transfer _ p * (32768*p*(p+2)*(p+4)*(p+6)*(p+8)*(p+10)*(p+12)*(p+14)/ (6435*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)*(p+13)*(p+15)))
    norm_num [transfer] <;> field_simp (disch:=positivity) <;> ring
  · change 524288*(p-1)*(p+2)^2*(p+4)*(p+6)*(p+8)*(p+10)*(p+12)*(p+14)*(p+16)*(p+18)*(p+20)*(23*p+310)/(1062347*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)*(p+13)*(p+15)*(p+17)*(p+19)*(p+21)*(2*p+27)) = transfer _ p * (262144*p*(p+2)*(p+4)*(p+6)*(p+8)*(p+10)*(p+12)*(p+14)*(p+16)*(p+18)/(46189*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)*(p+13)*(p+15)*(p+17)*(p+19)))
    norm_num [transfer] <;> field_simp (disch:=positivity) <;> ring
  · omega

theorem threshold_positive {p:ℚ} (hp:1<p) {l:ℕ} (small:l≤5) : 0<table p 0 l := by
  have pos:0<p:=by linarith
  rcases l with _|_|_|_|_|_|l
  · change 0 < (1 : ℚ)
    positivity
  · change 0 < (8*p*(p+2)/(3*(p+1)*(p+3)) : ℚ)
    positivity
  · change 0 < (128*p*(p+2)*(p+4)*(p+6)/(35*(p+1)*(p+3)*(p+5)*(p+7)) : ℚ)
    positivity
  · change 0 < (1024*p*(p+2)*(p+4)*(p+6)*(p+8)*(p+10) / (231*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)) : ℚ)
    positivity
  · change 0 < (32768*p*(p+2)*(p+4)*(p+6)*(p+8)*(p+10)*(p+12)*(p+14)/ (6435*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)*(p+13)*(p+15)) : ℚ)
    positivity
  · change 0 < (262144*p*(p+2)*(p+4)*(p+6)*(p+8)*(p+10)*(p+12)*(p+14)*(p+16)*(p+18)/(46189*(p+1)*(p+3)*(p+5)*(p+7)*(p+9)*(p+11)*(p+13)*(p+15)*(p+17)*(p+19)) : ℚ)
    positivity
  · omega

theorem same_spin_ratio {p:ℚ} (hp:1<p) {l:ℕ} (small:l≤5) :
    table p 1 l / table p 0 l = transfer (2*(l:ℚ)) p := by
  rw [factor hp small,mul_div_cancel_right₀ _ (threshold_positive hp small).ne']
#print axioms same_spin_ratio
end AdS4CFT3.MellinOddKKFirstRadialTransferTable
