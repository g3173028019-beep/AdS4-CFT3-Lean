import AdS4CFT3.MellinOddKKThirdRadialActualDirect
import AdS4CFT3.MellinOddRRAllOddChargeNineThirdResidue
import AdS4CFT3.MellinOddRRAllOddChargeNineSecondTree
/-!
# Actual p=9 q=3 tree insertion for Mellin s19 / physical τ15 optical cut

The fixed physical charge exact second and third rational
residue cancellations attach to the original generic direct
absolute recurrence. The previous generic bivariate combine
is not replayed; the actual p9 spectrum is proven independently.
-/
namespace AdS4CFT3.MellinOddRRAllOddChargeNineThirdTree
open MellinOddKKChargeReadout (spectrum head₀ a₀)
open MellinOddKKThirdRadialPrimaryFactor (closed factor reducedClosed poly)
open MellinOddKKCollinearDirectIncoming (weight)
noncomputable section

def gain (J:ℚ):ℚ:=160*(2*J + 9)*(2*J + 11)*(2*J + 13)*(32*J^6 + 1728*J^5 + 34728*J^4 + 317088*J^3 + 1305198*J^2 + 2358396*J + 1498129)/(3*(J + 5)*(J + 6)*(J + 7)*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 29)*(2*J + 31)*(2*J + 33))

def headRatio (J:ℚ):ℚ:=231*(J + 5)*(J + 6)*(2*J + 15)*(2*J + 17)/(870400*(J + 8)*(J + 9)*(2*J + 9)*(2*J + 11))


theorem heads (J:ℕ):head₀ 9 3 J=head₀ 9 0 J*headRatio J:=by
  unfold head₀
  rw [show 2*3+J=J+6 by omega,pow_add]
  unfold MellinOddKKChargeReadout.ward₀ headRatio
  norm_num
  field_simp (disch:=positivity) <;> ring

theorem ratio_coeff {J:ℚ} (H:0≤J):closed (13/2) J=gain J*headRatio J:=by
  unfold closed factor reducedClosed poly gain headRatio
  norm_num
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp (disch:=positivity)
  ring_nf
  all_goals (field_simp (disch:=positivity) <;> ring)

theorem reduction:MellinOddKKThirdRadialActualDirect.SecondReduction 9:=by
  intro J
  have H:=MellinOddRRAllOddChargeNineSecondResidue.exact (J:=((J:ℕ):ℚ)) (by positivity)
  norm_num only [a₀,show ((9:ℚ)+4)/2=13/2 by norm_num]
  exact H

theorem actualClosed (l:ℕ):spectrum 9 3 l=weight (13/2) (2*l)*closed (13/2) (2*l:ℕ)/head₀ 9 3 (2*l):=by
  have H:=MellinOddKKThirdRadialActualDirect.actualResidual 9 l (by norm_num) reduction
  norm_num only [Nat.cast_ofNat,a₀,show ((9:ℚ)+4)/2=13/2 by norm_num] at H
  rw [H,MellinOddRRAllOddChargeNineThirdResidue.reduced (by positivity)]

theorem actual (l:ℕ):spectrum 9 3 l=spectrum 9 0 l*gain (2*l:ℕ):=by
  have H:=MellinOddKKSecondRadialActualAncestors.leadingHead 9 l (by norm_num)
  norm_num only [Nat.cast_ofNat,a₀,show ((9:ℚ)+4)/2=13/2 by norm_num] at H
  rw [actualClosed,ratio_coeff (Nat.cast_nonneg (α:=ℚ) (2*l))]
  apply (div_eq_iff (MellinOddKKFiniteWardWindow.head_pos (by norm_num:1<(9:ℚ)) 3 (2*l)).ne').2
  rw [←H,heads]
  ring

#print axioms actual
end
end AdS4CFT3.MellinOddRRAllOddChargeNineThirdTree
