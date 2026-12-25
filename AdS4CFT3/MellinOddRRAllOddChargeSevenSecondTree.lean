import AdS4CFT3.MellinOddRRAllOddChargeSevenSecondResidue
import AdS4CFT3.MellinOddKKSecondRadialActualAncestors
import AdS4CFT3.MellinOddRRAllOddPrimaryRecurrence
/-!
# Actual charge-seven q=2 tree primary, all even spins, for τ15 RR

The genuine five-ancestor tree Ward residual is already
proved independently of the RR source. Its fixed physical
charge p=3 denominator clearing and actual Ward head
ratio give the explicit specialized tree primary factor.
No historical finite-spin table or generic failed combine
is used as a premise.
-/
namespace AdS4CFT3.MellinOddRRAllOddChargeSevenSecondTree
open MellinOddKKChargeReadout (spectrum head₀ a₀)
open MellinOddKKSecondRadialPrimaryFactor (residue simplified poly)
open MellinOddRRAllOddPrimaryRecurrence (absHead)
noncomputable section

def quartic (J:ℚ):ℚ:=40*J^4+1120*J^3+9716*J^2+26264*J+20895
def gain (J:ℚ):ℚ:=24*(2*J+7)*(2*J+9)*quartic J/(7*(J+4)*(J+5)*(2*J+3)*(2*J+5)*(2*J+23)*(2*J+25))

def headRatio (J:ℚ):ℚ:=315*(J+4)*(J+5)*(2*J+11)*(2*J+13)/
  (73216*(J+6)*(J+7)*(2*J+7)*(2*J+9))

theorem heads (J:ℕ):head₀ 7 2 J=head₀ 7 0 J*headRatio J:=by
  unfold head₀
  rw [show 2*2+J=J+4 by omega,pow_add]
  unfold MellinOddKKChargeReadout.ward₀ headRatio
  norm_num
  field_simp (disch:=positivity) <;> ring

theorem ratio_coeff {J:ℚ} (H:0≤J):simplified (11/2) J=gain J*headRatio J:=by
  unfold simplified poly gain quartic headRatio
  norm_num
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp (disch:=positivity)
  ring_nf

theorem actual (l:ℕ):spectrum 7 2 l=spectrum 7 0 l*gain (2*l:ℕ):=by
  have H:=MellinOddKKSecondRadialActualAncestors.actualResidual 7 l (by norm_num)
  have E:=MellinOddKKSecondRadialActualAncestors.leadingHead 7 l (by norm_num)
  norm_num only [Nat.cast_ofNat,a₀] at H E
  rw [H,MellinOddRRAllOddChargeSevenSecondResidue.exact (Nat.cast_nonneg (α:=ℚ) (2*l)),
    ratio_coeff (Nat.cast_nonneg (α:=ℚ) (2*l))]
  apply (div_eq_iff (MellinOddKKFiniteWardWindow.head_pos (by norm_num:1<(7:ℚ)) 2 (2*l)).ne').2
  rw [←E,heads]
  ring

#print axioms actual
end
end AdS4CFT3.MellinOddRRAllOddChargeSevenSecondTree
