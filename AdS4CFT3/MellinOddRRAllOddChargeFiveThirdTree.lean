import AdS4CFT3.MellinOddKKThirdRadialActualDirect
import AdS4CFT3.MellinOddRRAllOddChargeFiveThirdResidue
import AdS4CFT3.MellinOddRRAllOddChargeFiveSecondTree
/-!
# Actual p=5 q=3 tree insertion for τ15 optical cut

The fixed physical charge exact second and third rational
residue cancellations attach to the original generic direct
absolute recurrence. The previous generic bivariate combine
is not replayed; the actual p5 spectrum is proven independently.
-/
namespace AdS4CFT3.MellinOddRRAllOddChargeFiveThirdTree
open MellinOddKKChargeReadout (spectrum head₀ a₀)
open MellinOddKKThirdRadialPrimaryFactor (closed factor reducedClosed poly)
open MellinOddKKCollinearDirectIncoming (weight)
noncomputable section

def sextic (J:ℚ):ℚ:=64*J^6+2688*J^5+42952*J^4+324576*J^3+1184386*J^2+1983324*J+1197531
def gain (J:ℚ):ℚ:=32*(2*J+9)*sextic J/
    (5*(J+3)*(J+4)*(J+5)*(2*J+3)*(2*J+21)*(2*J+23)*(2*J+25))
def headRatio (J:ℚ):ℚ:=175*(J+3)*(J+4)*(2*J+11)*(2*J+13)/
    (585728*(J+6)*(J+7)*(2*J+5)*(2*J+7))

theorem heads (J:ℕ):head₀ 5 3 J=head₀ 5 0 J*headRatio J:=by
  unfold head₀
  rw [show 2*3+J=J+6 by omega,pow_add]
  unfold MellinOddKKChargeReadout.ward₀ headRatio
  norm_num
  field_simp (disch:=positivity) <;> ring

theorem ratio_coeff {J:ℚ} (H:0≤J):closed (9/2) J=gain J*headRatio J:=by
  unfold closed factor reducedClosed poly gain sextic headRatio
  norm_num
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp (disch:=positivity)
  ring_nf
  all_goals (field_simp (disch:=positivity) <;> ring)

theorem reduction:MellinOddKKThirdRadialActualDirect.SecondReduction 5:=by
  intro J
  have H:=MellinOddRRAllOddChargeFiveSecondResidue.exact (J:=((J:ℕ):ℚ)) (by positivity)
  norm_num only [a₀,show ((5:ℚ)+4)/2=9/2 by norm_num]
  exact H

theorem actualClosed (l:ℕ):spectrum 5 3 l=weight (9/2) (2*l)*closed (9/2) (2*l:ℕ)/head₀ 5 3 (2*l):=by
  have H:=MellinOddKKThirdRadialActualDirect.actualResidual 5 l (by norm_num) reduction
  norm_num only [Nat.cast_ofNat,a₀,show ((5:ℚ)+4)/2=9/2 by norm_num] at H
  rw [H,MellinOddRRAllOddChargeFiveThirdResidue.reduced (by positivity)]

theorem actual (l:ℕ):spectrum 5 3 l=spectrum 5 0 l*gain (2*l:ℕ):=by
  have H:=MellinOddKKSecondRadialActualAncestors.leadingHead 5 l (by norm_num)
  norm_num only [Nat.cast_ofNat,a₀,show ((5:ℚ)+4)/2=9/2 by norm_num] at H
  rw [actualClosed,ratio_coeff (Nat.cast_nonneg (α:=ℚ) (2*l))]
  apply (div_eq_iff (MellinOddKKFiniteWardWindow.head_pos (by norm_num:1<(5:ℚ)) 3 (2*l)).ne').2
  rw [←H,heads]
  ring

#print axioms actual
end
end AdS4CFT3.MellinOddRRAllOddChargeFiveThirdTree
