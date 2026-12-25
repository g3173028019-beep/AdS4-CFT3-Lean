import AdS4CFT3.MellinOddRRAllOddChargeThreeSecondResidue
import AdS4CFT3.MellinOddKKSecondRadialActualAncestors
import AdS4CFT3.MellinOddRRAllOddPrimaryRecurrence
/-!
# Actual charge-three q=2 tree primary, all even spins, for τ11 RR

The genuine five-ancestor tree Ward residual is already
proved independently of the RR source. Its fixed physical
charge p=3 denominator clearing and actual Ward head
ratio give the explicit specialized tree primary factor.
No historical finite-spin table or generic failed combine
is used as a premise.
-/
namespace AdS4CFT3.MellinOddRRAllOddChargeThreeSecondTree
open MellinOddKKChargeReadout (spectrum head₀ a₀)
open MellinOddKKSecondRadialPrimaryFactor (residue simplified poly)
open MellinOddRRAllOddPrimaryRecurrence (absHead)
noncomputable section

def quartic (J:ℚ):ℚ:=24*J^4+480*J^3+3140*J^2+7400*J+5451
def gain (J:ℚ):ℚ:=4*quartic J/(3*(J+2)*(J+3)*(2*J+15)*(2*J+17))

def headRatio (J:ℚ):ℚ:=5*(J+2)*(J+3)*(2*J+7)*(2*J+9)/
  (896*(J+4)*(J+5)*(2*J+3)*(2*J+5))

theorem heads (J:ℕ):head₀ 3 2 J=head₀ 3 0 J*headRatio J:=by
  unfold head₀
  rw [show 2*2+J=J+4 by omega,pow_add]
  unfold MellinOddKKChargeReadout.ward₀ headRatio
  norm_num
  field_simp (disch:=positivity) <;> ring

theorem abs_heads (J:ℕ):absHead 2 J=absHead 0 J*headRatio J:=by
  unfold absHead
  rw [heads]
  ring

theorem ratio_coeff {J:ℚ} (H:0≤J):simplified (7/2) J=gain J*headRatio J:=by
  unfold simplified poly gain quartic headRatio
  norm_num
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp (disch:=positivity)
  ring_nf

theorem actual (l:ℕ):spectrum 3 2 l=spectrum 3 0 l*gain (2*l:ℕ):=by
  have H:=MellinOddKKSecondRadialActualAncestors.actualResidual 3 l (by norm_num)
  have E:=MellinOddKKSecondRadialActualAncestors.leadingHead 3 l (by norm_num)
  norm_num only [Nat.cast_ofNat,a₀] at H E
  rw [H,MellinOddRRAllOddChargeThreeSecondResidue.exact (Nat.cast_nonneg (α:=ℚ) (2*l)),
    ratio_coeff (Nat.cast_nonneg (α:=ℚ) (2*l))]
  apply (div_eq_iff (MellinOddKKFiniteWardWindow.head_pos (by norm_num:1<(3:ℚ)) 2 (2*l)).ne').2
  rw [←E,heads]
  ring

#print axioms actual
end
end AdS4CFT3.MellinOddRRAllOddChargeThreeSecondTree
