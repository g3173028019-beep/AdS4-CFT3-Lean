import AdS4CFT3.MellinOddRROddSevenBarnesCrossing
import Mathlib.RingTheory.Binomial
import Mathlib.Algebra.Field.NegOnePow
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
/-!
# Exact current complex Gamma-contour Pfaff reflection

Apply Mathlib's Chu-Vandermonde identity for complex
binomial rings to the actual Barnes line. Gamma recurrence
identifies its ascending Pochhammer Taylor insertions.
The finite true/false angular kernel relation is proved
without a historical imported Pfaff or crossing assertion.
Only ordinary integrability of the original false kernel
remains the established analytic contour premise.
-/
namespace AdS4CFT3.MellinOddRROddSevenActualContourPfaff
open Real Finset MeasureTheory Polynomial
open MellinOddKKCompositionQuadrature (poch)
open MellinOddRROddSevenBarnesCrossing (w ker ContourInput)
open MellinOddRROddAnalyticInputs (barnesKernel)
noncomputable section

def M (a:ℂ) (n:ℕ):ℂ:=(ascPochhammer ℂ n).eval a/(n.factorial:ℂ)

theorem poch_cast (a:ℚ) (n:ℕ):(poch a n:ℂ)=(ascPochhammer ℂ n).eval (a:ℂ):=by
  induction n with
  | zero=>simp [poch]
  | succ n ih=>
    rw [poch,ascPochhammer_succ_right,eval_mul,eval_add,eval_X]
    push_cast
    rw [ih,eval_natCast]
    ring

theorem multi (a:ℂ) (n:ℕ):Ring.multichoose a n=M a n:=by
  apply (eq_div_iff (by exact_mod_cast n.factorial_ne_zero)).2
  have H:=Ring.factorial_nsmul_multichoose_eq_ascPochhammer a n
  rw [nsmul_eq_mul,ascPochhammer_smeval_eq_eval] at H
  linear_combination H

theorem negative_choose (a:ℂ) (n:ℕ):
    Ring.choose (-a) n=(-1:ℂ)^n*M a n:=by
  rw [Ring.choose_neg',multi,Units.smul_def,zsmul_eq_mul,Int.cast_negOnePow_natCast]

theorem finite (a c:ℂ) (n:ℕ):
    M (a-c) n=∑i∈range (n+1),(-1:ℂ)^i*M c i*M (a+i) (n-i):=by
  rw [←multi,Ring.multichoose_eq,
    show a-c+(n:ℂ)-1=(-c)+(a+n-1) by ring,
    Ring.add_choose_eq n (Commute.all _ _),Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro i hi
  have I:i≤n:=by have:=mem_range.mp hi;omega
  rw [negative_choose,
    show a+(n:ℂ)-1=(a+i)+((n-i:ℕ):ℂ)-1 by rw [Nat.cast_sub I];ring,
    ←Ring.multichoose_eq,multi]

def z (y:ℝ):ℂ:=(7/4:ℂ)+y*Complex.I

theorem zpositive (y:ℝ):0<(z y).re:=by unfold z;simp

theorem gamma_ratio (y:ℝ) (n:ℕ):
    Complex.Gamma (z y+n)/(n.factorial:ℂ)=Complex.Gamma (z y)*M (z y) n:=by
  have H:∀k:ℕ,z y≠-k:=by
    intro k K
    have T:=congrArg Complex.re K
    simp at T
    linarith [zpositive y,Nat.cast_nonneg (α:=ℝ) k]
  have G:=Complex.Gamma_add_nat_div_Gamma_eq (n:=n) (z y) H
  unfold M
  rw [←G]
  have Q:Complex.Gamma (z y)≠0:=Complex.Gamma_ne_zero H
  field_simp [Q] <;> ring

theorem row_false (n k:ℕ) (y:ℝ):
    ker false n k y=ker false 0 k y*M (z y) n:=by
  unfold ker barnesKernel
  simp only [Bool.false_eq_true,ite_false,Nat.cast_zero,add_zero,Nat.factorial_zero,Nat.cast_one,div_one]
  unfold z at *
  have H:=gamma_ratio y n
  unfold z at H
  simp only [div_eq_mul_inv,mul_inv_rev] at H ⊢
  calc
    _=Complex.Gamma (7/4+(y:ℂ)*Complex.I)*
      (Complex.Gamma (7/4+(y:ℂ)*Complex.I+n)*(n.factorial:ℂ)⁻¹)*
      Complex.Gamma (7/4-(y:ℂ)*Complex.I)^2*((k:ℂ)+4-(7/4+(y:ℂ)*Complex.I))⁻¹:=by ring
    _=_:=by simp only [div_eq_mul_inv];rw [H];ring

theorem row_true (n k:ℕ) (y:ℝ):
    ker true n k y=ker false 0 k y*M (z (-y)) n:=by
  unfold ker barnesKernel
  simp only [ite_true,Bool.false_eq_true,ite_false,Nat.cast_zero,add_zero,Nat.factorial_zero,Nat.cast_one,div_one]
  have H:=gamma_ratio (-y) n
  unfold z at H ⊢
  push_cast at H ⊢
  rw [show (7/4:ℂ)+(-(y:ℂ))*Complex.I+n=7/4+n-y*Complex.I by ring,
    show (7/4:ℂ)+(-(y:ℂ))*Complex.I=7/4-y*Complex.I by ring] at H
  rw [show (7/4:ℂ)+(-(y:ℂ))*Complex.I=7/4-y*Complex.I by ring]
  simp only [div_eq_mul_inv,mul_inv_rev] at H ⊢
  calc
    _=Complex.Gamma (7/4+(y:ℂ)*Complex.I)^2*
      (Complex.Gamma (7/4+n-(y:ℂ)*Complex.I)*(n.factorial:ℂ)⁻¹)*
      Complex.Gamma (7/4-(y:ℂ)*Complex.I)*((k:ℂ)+4-(7/4+(y:ℂ)*Complex.I))⁻¹:=by ring
    _=_:=by simp only [div_eq_mul_inv];rw [H];ring

theorem w_cast (n i:ℕ):(w n i:ℂ)=(-1:ℂ)^i*M (7/2+i) (n-i):=by
  unfold w M
  push_cast
  rw [poch_cast]
  push_cast
  ring

theorem fixed (n k:ℕ):
    ker true n k=fun y=>∑i∈range (n+1),(w n i:ℂ)*ker false i k y:=by
  funext y
  rw [row_true,show z (-y)=(7/2:ℂ)-z y by unfold z;push_cast;ring,finite,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [w_cast,row_false i k y]
  ring

theorem contour (I:∀n k:ℕ,Integrable (ker false n k)):ContourInput:=⟨I,fixed⟩

#print axioms fixed
#print axioms contour
end
end AdS4CFT3.MellinOddRROddSevenActualContourPfaff
