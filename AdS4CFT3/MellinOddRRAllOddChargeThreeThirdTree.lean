import AdS4CFT3.MellinOddRRAllOddChargeThreeThirdActual
import AdS4CFT3.MellinOddRRAllOddPrimaryRecurrence
/-!
# True p=3 q=3 tree primary and absolute Ward head

The original four-pole source and nine real ancestors were
evaluated independently. The p=3 gain is a fixed-charge
one-variable rational expression, not a fit to τ13 RR.
-/
namespace AdS4CFT3.MellinOddRRAllOddChargeThreeThirdTree
open MellinOddKKChargeReadout (spectrum head₀)
open MellinOddKKThirdRadialPrimaryFactor (closed factor reducedClosed poly)
open MellinOddRRAllOddPrimaryRecurrence (absHead)
noncomputable section

def quartic (J:ℚ):ℚ:=8*J^4+192*J^3+1508*J^2+4272*J+3515
def gain (J:ℚ):ℚ:=8*(2*J^2+24*J+47)*quartic J/
    ((J+2)*(J+3)*(J+4)*(2*J+17)*(2*J+19)*(2*J+21))
def headRatio (J:ℚ):ℚ:=25*(J+2)*(J+3)*(2*J+9)*(2*J+11)/
    (67584*(J+5)*(J+6)*(2*J+3)*(2*J+5))

theorem heads (J:ℕ):head₀ 3 3 J=head₀ 3 0 J*headRatio J:=by
  unfold head₀
  rw [show 2*3+J=J+6 by omega,pow_add]
  unfold MellinOddKKChargeReadout.ward₀ headRatio
  norm_num
  field_simp (disch:=positivity) <;> ring

theorem abs_heads (J:ℕ):absHead 3 J=absHead 0 J*headRatio J:=by
  unfold absHead
  rw [heads]
  ring

theorem ratio_coeff {J:ℚ} (H:0≤J):closed (7/2) J=gain J*headRatio J:=by
  unfold closed factor reducedClosed poly gain quartic headRatio
  norm_num
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp (disch:=positivity)
  ring_nf
  all_goals (field_simp (disch:=positivity) <;> ring)

theorem actual (l:ℕ):spectrum 3 3 l=spectrum 3 0 l*gain (2*l:ℕ):=by
  rw [MellinOddRRAllOddChargeThreeThirdActual.actualClosed,ratio_coeff (Nat.cast_nonneg (α:=ℚ) (2*l))]
  apply (div_eq_iff (MellinOddKKFiniteWardWindow.head_pos (by norm_num:1<(3:ℚ)) 3 (2*l)).ne').2
  rw [←MellinOddRRAllOddChargeThreeThirdActual.head0,heads]
  ring

#print axioms actual
end
end AdS4CFT3.MellinOddRRAllOddChargeThreeThirdTree
