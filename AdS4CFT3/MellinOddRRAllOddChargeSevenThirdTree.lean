import AdS4CFT3.MellinOddKKThirdRadialActualDirect
import AdS4CFT3.MellinOddRRAllOddChargeSevenThirdResidue
import AdS4CFT3.MellinOddRRAllOddChargeSevenSecondTree
/-!
# Actual p=7 q=3 tree insertion for Mellin s17 / physical τ13 optical cut

The fixed physical charge exact second and third rational
residue cancellations attach to the original generic direct
absolute recurrence. The previous generic bivariate combine
is not replayed; the actual p7 spectrum is proven independently.
-/
namespace AdS4CFT3.MellinOddRRAllOddChargeSevenThirdTree
open MellinOddKKChargeReadout (spectrum head₀ a₀)
open MellinOddKKThirdRadialPrimaryFactor (closed factor reducedClosed poly)
open MellinOddKKCollinearDirectIncoming (weight)
noncomputable section

def sextic (J:ℚ):ℚ:=80*J^6 + 3840*J^5 + 69296*J^4 + 579072*J^3 + 2257790*J^2 + 3946464*J + 2453175
def gain (J:ℚ):ℚ:=80*(2*J + 9)*(2*J + 11)/(7*(J + 4)*(J + 5)*(J + 6)*(2*J + 3)*(2*J + 5)*(2*J + 25)*(2*J + 27)*(2*J + 29))*sextic J

def headRatio (J:ℚ):ℚ:=147*(J + 4)*(J + 5)*(2*J + 13)*(2*J + 15)/(532480*(J + 7)*(J + 8)*(2*J + 7)*(2*J + 9))


theorem heads (J:ℕ):head₀ 7 3 J=head₀ 7 0 J*headRatio J:=by
  unfold head₀
  rw [show 2*3+J=J+6 by omega,pow_add]
  unfold MellinOddKKChargeReadout.ward₀ headRatio
  norm_num
  field_simp (disch:=positivity) <;> ring

theorem ratio_coeff {J:ℚ} (H:0≤J):closed (11/2) J=gain J*headRatio J:=by
  unfold closed factor reducedClosed poly gain sextic headRatio
  norm_num
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp (disch:=positivity)
  ring_nf
  all_goals (field_simp (disch:=positivity) <;> ring)

theorem reduction:MellinOddKKThirdRadialActualDirect.SecondReduction 7:=by
  intro J
  have H:=MellinOddRRAllOddChargeSevenSecondResidue.exact (J:=((J:ℕ):ℚ)) (by positivity)
  norm_num only [a₀,show ((7:ℚ)+4)/2=11/2 by norm_num]
  exact H

theorem actualClosed (l:ℕ):spectrum 7 3 l=weight (11/2) (2*l)*closed (11/2) (2*l:ℕ)/head₀ 7 3 (2*l):=by
  have H:=MellinOddKKThirdRadialActualDirect.actualResidual 7 l (by norm_num) reduction
  norm_num only [Nat.cast_ofNat,a₀,show ((7:ℚ)+4)/2=11/2 by norm_num] at H
  rw [H,MellinOddRRAllOddChargeSevenThirdResidue.reduced (by positivity)]

theorem actual (l:ℕ):spectrum 7 3 l=spectrum 7 0 l*gain (2*l:ℕ):=by
  have H:=MellinOddKKSecondRadialActualAncestors.leadingHead 7 l (by norm_num)
  norm_num only [Nat.cast_ofNat,a₀,show ((7:ℚ)+4)/2=11/2 by norm_num] at H
  rw [actualClosed,ratio_coeff (Nat.cast_nonneg (α:=ℚ) (2*l))]
  apply (div_eq_iff (MellinOddKKFiniteWardWindow.head_pos (by norm_num:1<(7:ℚ)) 3 (2*l)).ne').2
  rw [←H,heads]
  ring

#print axioms actual
end
end AdS4CFT3.MellinOddRRAllOddChargeSevenThirdTree
