import AdS4CFT3.D4FluxRaritaHopfPolynomialDirac
import Mathlib.Algebra.MvPolynomial.Basic

/-! # Charge preservation of the all-level null Dirac and slash operators

A monomial in the independent z_i polynomial coordinates carries
the sum of its exponents times the vector signs ±1. Add the actual
Fock spinor weight. The null Dirac preserves this total charge:
a derivative lowers coordinate weight and the corresponding nonzero
Clifford coefficient exactly raises the spinor weight by that amount.
The dual slash operator also preserves it, using the opposite null
Clifford axis and its inverse metric factor 1/2. This holds for an
arbitrary integer charge predicate, in particular each lens deck
character or each exact unit-GNO sector. -/
noncomputable section
namespace AdS4CFT3.D4FluxRaritaHopfPolynomialCharge
open D4FluxRaritaActualPolynomialOps (F P dp_apply)
open D4FluxRaritaHopfPolynomialDirac
open D4FluxRaritaHopfNullClifford
open D4FluxChiralRaritaTwoFormRank (Axis)
open D4FluxEightCliffordChiralRealization (Ket flip)
open MvPolynomial
abbrev Ex:=Axis→₀ℕ
def monoWeight (e:Ex):ℤ:=∑i:Axis,(e i:ℤ)*vectorWeight i
def totalWeight (c:Bool) (b:Ket) (e:Ex):ℤ:=monoWeight e+spinWeight c b
def selected (P:ℤ→Prop) (f:F):Prop:=
  ∀ c b e,(f c b).coeff e≠0→P (totalWeight c b e)
theorem weight_inc (e:Ex) (i:Axis):
    monoWeight (e+Finsupp.single i 1)=monoWeight e+vectorWeight i:=by
  classical
  simp only [monoWeight,Finsupp.add_apply,Nat.cast_add,add_mul,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h;simp [Finsupp.single_eq_of_ne h]
  · simp
theorem weight_diff (e:Ex) (i:Axis) (he:e i≠0):
    monoWeight (e-Finsupp.single i 1)=monoWeight e-vectorWeight i:=by
  have E:=weight_inc (e-Finsupp.single i 1) i
  rw [Finsupp.sub_add_single_one_cancel he] at E
  omega
theorem weight_dual:∀i:Axis,vectorWeight (dual i)= -vectorWeight i:=by decide
theorem dirac_charge (c:Bool) (i:Axis) (b:Ket) (e:Ex) (h:active c i b=true):
    totalWeight (!c) (flip i b) (e+Finsupp.single i 1)=totalWeight c b e:=by
  unfold totalWeight
  rw [weight_inc,weight_step c i b h];ring

theorem coeff_dirac (f:F) (c:Bool) (b:Ket) (e:Ex):
    (nullD f c b).coeff e=∑i:Axis,(coefficient c i b:ℂ)*
      ((f (!c) (flip i b)).coeff (e+Finsupp.single i 1)*(e i+1:ℂ)):=by
  simp only [nullD,Finset.sum_apply,MvPolynomial.coeff_sum,null_apply,dp_apply,
    coeff_C_mul,coeff_pderiv]
theorem D_preserves (P:ℤ→Prop) (f:F) (h:selected P f):selected P (nullD f):=by
  intro c b e H
  by_contra N
  apply H
  rw [coeff_dirac]
  apply Finset.sum_eq_zero
  intro i _
  cases A:active c i b
  · simp [coefficient_zero A]
  · have Z:(f (!c) (flip i b)).coeff (e+Finsupp.single i 1)=0:=by
      by_contra hn
      have E:=h (!c) (flip i b) (e+Finsupp.single i 1) hn
      rw [dirac_charge c i b e A] at E
      exact N E
    simp [Z]

/-- Inverse metric contraction, with actual dual Clifford divided by two. -/
def nullSlash (f:F):F:=
  fun c b=>∑i:Axis,X i*C (((coefficient c (dual i) b:ℂ)/2))*f (!c) (flip (dual i) b)
theorem slash_charge (c:Bool) (i:Axis) (b:Ket) (e:Ex) (h:active c (dual i) b=true)
    (he:e i≠0):
    totalWeight (!c) (flip (dual i) b) (e-Finsupp.single i 1)=totalWeight c b e:=by
  unfold totalWeight
  rw [weight_diff e i he,weight_step c (dual i) b h,weight_dual]
  ring
theorem slash_preserves (P:ℤ→Prop) (f:F) (h:selected P f):
    selected P (nullSlash f):=by
  classical
  intro c b e H
  by_contra N
  apply H
  simp only [nullSlash,MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [mul_assoc,coeff_X_mul']
  by_cases E:e i≠0
  · have M:i∈e.support:=Finsupp.mem_support_iff.mpr E
    rw [if_pos M,coeff_C_mul]
    cases A:active c (dual i) b
    · simp [coefficient_zero A]
    · have Z:(f (!c) (flip (dual i) b)).coeff (e-Finsupp.single i 1)=0:=by
        by_contra hn
        have J:=h (!c) (flip (dual i) b) (e-Finsupp.single i 1) hn
        rw [slash_charge c i b e A E] at J
        exact N J
      simp [Z]
  · have M:i∉e.support:=by simpa [Finsupp.mem_support_iff] using E
    rw [if_neg M]
theorem cubic_preserves (P:ℤ→Prop) (f:F) (h:selected P f):
    selected P (nullD (nullD (nullD f))):=D_preserves P _ (D_preserves P _ (D_preserves P f h))
end AdS4CFT3.D4FluxRaritaHopfPolynomialCharge
#print axioms AdS4CFT3.D4FluxRaritaHopfPolynomialCharge.D_preserves
#print axioms AdS4CFT3.D4FluxRaritaHopfPolynomialCharge.slash_preserves
