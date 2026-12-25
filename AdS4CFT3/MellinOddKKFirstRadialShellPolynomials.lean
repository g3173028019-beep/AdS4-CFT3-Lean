import AdS4CFT3.MellinOddKKFirstRadialMarkPolynomials
/-!
# Summing the true marked Newton polynomials of both first-depth shells

The three quadratic-column coefficients are combined with the six
separately evaluated marked Mellin/Barnes polynomials. The second
radial shell contributes the unchanged common denominator wave.
All beta weights and Newton signs enter before solving the
two-wave coefficients.
-/
namespace AdS4CFT3.MellinOddKKFirstRadialShellPolynomials
set_option maxHeartbeats 1000000
open Finset Polynomial
open MellinOddKKDescendantTaylorPolynomial (marked eval_fin)
open MellinOddKKFirstRadialMarkPolynomials (P Cwidth six)
open MellinOddKKFirstRadialMarkedCoefficients (top middle bottom beta_one beta_two)
open MellinOddKKDirichletNodeFunctional (B)
noncomputable section

def beta₂ (A:ℚ):ℚ:=(A+1/2)/(4*A)

def polynomial (A J P₀ C₀ x:ℚ):ℚ:=
  (A+J)/A*x*(x-1)+J*(J-1)/A^2*(x*P₀-x*(C₀+1)/2)-
    J*(J-1)/A^2*(P₀*(P₀+1)-P₀*(C₀+1)+beta₂ A*C₀*(C₀+1))

theorem first {A:ℚ} (ha:1/2<A) (j x:ℕ):
    let s:=2*j
    let J:=s+2
    (marked (A+1) (A-1/2) A s J J 1).eval (x:ℚ)=
      polynomial A J (P (A+1) s x) (Cwidth (A+1) s x) x:=by
  let s:=2*j;let J:=s+2
  change (marked (A+1) (A-1/2) A s J J 1).eval (x:ℚ)=
      polynomial A J (P (A+1) s x) (Cwidth (A+1) s x) x
  have A0:0<A:=by linarith
  have T0:0<A-1/2:=by linarith
  have J0:2≤J:=by unfold J;omega
  obtain ⟨H00,H10,H11,H20,H21,H22⟩:=six (A+1) j x
  change (MellinOddKKMarkedCollinearPolynomial.mark (A+1) s J J 0 0).eval (x:ℚ)=_ at H00
  change (MellinOddKKMarkedCollinearPolynomial.mark (A+1) s J J 1 0).eval (x:ℚ)=_ at H10
  change (MellinOddKKMarkedCollinearPolynomial.mark (A+1) s J J 1 1).eval (x:ℚ)=_ at H11
  change (MellinOddKKMarkedCollinearPolynomial.mark (A+1) s J J 2 0).eval (x:ℚ)=_ at H20
  change (MellinOddKKMarkedCollinearPolynomial.mark (A+1) s J J 2 1).eval (x:ℚ)=_ at H21
  change (MellinOddKKMarkedCollinearPolynomial.mark (A+1) s J J 2 2).eval (x:ℚ)=_ at H22
  unfold marked
  rw [show 2*1=2 by decide,min_eq_right J0]
  simp only [eval_fin,eval_mul,eval_C,sum_range_succ,sum_range_zero,zero_add]
  norm_num only [Nat.cast_ofNat,Nat.choose, Nat.sub, pow_zero,pow_one,neg_mul,
    one_mul,mul_one,top A0,middle A0,bottom A0 J J0,
    MellinOddKKDirichletNodeFunctional.zero,beta_one T0,beta_two ha]
  simp only [eval_add,eval_mul,eval_C]
  rw [H00,H10,H11,H20,H21,H22]
  unfold polynomial beta₂
  ring

theorem second {A:ℚ} (j x:ℕ):
    let s:=2*j
    (marked (A+1) (A+1/2) (A+1) s (s+2) s 0).eval (x:ℚ)=
      Cwidth (A+1) s x*(Cwidth (A+1) s x+1):=by
  let s:=2*j
  change (marked (A+1) (A+1/2) (A+1) s (s+2) s 0).eval (x:ℚ)=_
  unfold marked
  rw [show min s (2*0)=0 by simp]
  norm_num only [Nat.mul_zero,zero_add,range_one,sum_singleton,eval_mul,eval_C,
    MellinOddKKFirstRadialMarkedCoefficients.unmarked,Nat.choose_zero_right,Nat.cast_one,
    Nat.sub_zero,pow_zero,MellinOddKKDirichletNodeFunctional.zero,mul_one,one_mul]
  exact MellinOddKKFirstRadialMarkPolynomials.unmarked (A+1) j x

#print axioms first
#print axioms second
end
end AdS4CFT3.MellinOddKKFirstRadialShellPolynomials
