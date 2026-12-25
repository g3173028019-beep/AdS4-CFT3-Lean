import AdS4CFT3.MellinOddRRAllOddChargeElevenSecondResidue
import AdS4CFT3.MellinOddKKSecondRadialActualAncestors
import AdS4CFT3.MellinOddRRAllOddPrimaryRecurrence
/-!
# Actual charge-eleven q=2 tree primary, all even spins, for Mellin s19 / physical τ15 RR

The genuine five-ancestor tree Ward residual is already
proved independently of the RR source. Its fixed physical
charge p=11 denominator clearing and actual Ward head
ratio give the explicit specialized tree primary factor.
No historical finite-spin table or generic failed combine
is used as a premise.
-/
namespace AdS4CFT3.MellinOddRRAllOddChargeElevenSecondTree
open MellinOddKKChargeReadout (spectrum head₀ a₀)
open MellinOddKKSecondRadialPrimaryFactor (residue simplified poly)
open MellinOddRRAllOddPrimaryRecurrence (absHead)
noncomputable section

def gain (J:ℚ):ℚ:=60*(2*J + 11)*(2*J + 13)*(56*J^4 + 2016*J^3 + 21668*J^2 + 63432*J + 52499)/(11*(J + 6)*(J + 7)*(2*J + 3)*(2*J + 5)*(2*J + 31)*(2*J + 33))


def headRatio (J:ℚ):ℚ:=1001*(J + 6)*(J + 7)*(2*J + 15)*(2*J + 17)/(244800*(J + 8)*(J + 9)*(2*J + 11)*(2*J + 13))


theorem heads (J:ℕ):head₀ 11 2 J=head₀ 11 0 J*headRatio J:=by
  unfold head₀
  rw [show 2*2+J=J+4 by omega,pow_add]
  unfold MellinOddKKChargeReadout.ward₀ headRatio
  norm_num
  field_simp (disch:=positivity) <;> ring

theorem ratio_coeff {J:ℚ} (H:0≤J):simplified (15/2) J=gain J*headRatio J:=by
  unfold simplified poly gain headRatio
  norm_num
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp (disch:=positivity)
  ring_nf

theorem actual (l:ℕ):spectrum 11 2 l=spectrum 11 0 l*gain (2*l:ℕ):=by
  have H:=MellinOddKKSecondRadialActualAncestors.actualResidual 11 l (by norm_num)
  have E:=MellinOddKKSecondRadialActualAncestors.leadingHead 11 l (by norm_num)
  norm_num only [Nat.cast_ofNat,a₀] at H E
  rw [H,MellinOddRRAllOddChargeElevenSecondResidue.exact (Nat.cast_nonneg (α:=ℚ) (2*l)),
    ratio_coeff (Nat.cast_nonneg (α:=ℚ) (2*l))]
  apply (div_eq_iff (MellinOddKKFiniteWardWindow.head_pos (by norm_num:1<(11:ℚ)) 2 (2*l)).ne').2
  rw [←E,heads]
  ring

#print axioms actual
end
end AdS4CFT3.MellinOddRRAllOddChargeElevenSecondTree
