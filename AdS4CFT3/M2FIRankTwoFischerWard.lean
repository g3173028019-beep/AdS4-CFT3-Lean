import AdS4CFT3.M2FIRankTwoLiteralTraceRadical
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MonoidAlgebra.Module
/-! # Polynomial Fischer readout of the actual FI sphere trace and center Ward
After summing all color sewings the source enters only through the
balanced off-diagonal occupation. Translating either diagonal entry
leaves that FI factor unchanged. Consequently multiplying an actual
closed insertion by Tr X has a free first-derivative adjoint on the
other insertion, while no positivity of the original measure is used. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2FIRankTwo
open Finset MvPolynomial M2FIRankTwoColorFlow
abbrev Occupation:=EdgeColor→₀ℕ

def wickMass (ζ:ℝ)(b:Occupation):ℂ:=(wickFactor (fun k=>b k):ℂ)*(exactGap (b (false,true)) ζ:ℂ)
def polynomialDual (ζ:ℝ)(Q:MatrixPoly):MatrixPoly→ₗ[ℂ]ℂ:=
  (Finsupp.lsum ℂ (fun b:Occupation=>LinearMap.mulRight ℂ (Q.coeff b*wickMass ζ b))).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

theorem dual_monomial (ζ:ℝ)(Q:MatrixPoly)(b:Occupation)(a:ℂ):
    polynomialDual ζ Q (monomial b a)=a*(Q.coeff b*wickMass ζ b):=by
  change (monomial b a:MatrixPoly).coeff.sum (fun e z=>z*(Q.coeff e*wickMass ζ e))=_
  exact MvPolynomial.sum_monomial_eq (zero_mul _)

theorem right_sum (ζ:ℝ)(P Q R:MatrixPoly):
    polynomialDual ζ (Q+R) P=polynomialDual ζ Q P+polynomialDual ζ R P:=by
  induction P using MvPolynomial.induction_on' with
  | add P₁ P₂ h k=>simp only [map_add,h,k];abel
  | monomial b a=>simp only [dual_monomial,MvPolynomial.coeff_add];ring

theorem right_scalar (ζ:ℝ)(P Q:MatrixPoly)(r:ℂ):
    polynomialDual ζ (r • Q) P=r*polynomialDual ζ Q P:=by
  induction P using MvPolynomial.induction_on' with
  | add P₁ P₂ h k=>rw [map_add,h,k,map_add,mul_add]
  | monomial b a=>simp only [dual_monomial,MvPolynomial.coeff_smul,smul_eq_mul];ring

def conjugateFields (P:MatrixPoly):MatrixPoly:=MvPolynomial.map (starRingEnd ℂ) P
theorem conjugate_packet {n:ℕ}(a:TraceType n→ℂ):
    conjugateFields (literalOperator a)=∑u:Kind n,star (coefficientVector a u) • monomial (encoding u) (1:ℂ):=by
  unfold conjugateFields;rw [actual_polynomial_expansion,map_sum];apply Finset.sum_congr rfl;intro u _
  rw [←(monomial (encoding u)).map_smul,←(monomial (encoding u)).map_smul,MvPolynomial.map_monomial]
  simp only [smul_eq_mul,mul_one,starRingEnd_apply]

theorem mass_of_inventory {n:ℕ}(u:Kind n)(ζ:ℝ):
    (normWeight u ζ:ℂ)=wickMass ζ (encoding u)/(2:ℂ)^n:=by
  have f:(fun k:EdgeColor=>(encoding u) k)=wholeCounts u:=by ext k;simp [encoding,wholeCounts]
  unfold normWeight wickMass;rw [f]
  have g:(encoding u) (false,true)=crossings u:=by simp [encoding,crossings]
  rw [g];push_cast;ring

/-- The original matrix integral on arbitrary complex closed packets is
the coefficient-space Fischer readout with the physical 2^(−n) jump. -/
theorem measured_fischer {n:ℕ}(a b:TraceType n→ℂ)(ζ:ℝ):
    pairing a b ζ=polynomialDual ζ (literalOperator b) (conjugateFields (literalOperator a))/(2:ℂ)^n:=by
  rw [protected_gram_factor,conjugate_packet,map_sum,Finset.sum_div];apply Finset.sum_congr rfl;intro u _
  rw [map_smul,dual_monomial,one_mul,measured_matrix_coefficient,mass_of_inventory];simp only [smul_eq_mul,RingHom.id_apply];ring

theorem raise_diagonal_weight (ζ:ℝ)(b:Occupation)(i:Bool):
    wickMass ζ (b+Finsupp.single (i,i) 1)=((b (i,i):ℂ)+1)*wickMass ζ b:=by
  cases i <;>
    simp [wickMass,wickFactor,Fintype.prod_prod_type,Fintype.prod_bool,Finsupp.single_apply,
      Nat.factorial_succ] <;>ring

theorem diagonal_creation (ζ:ℝ)(Q P:MatrixPoly)(i:Bool):
    polynomialDual ζ Q (X (i,i)*P)=polynomialDual ζ (pderiv (i,i) Q) P:=by
  induction P using MvPolynomial.induction_on' with
  | add P₁ P₂ h k=>rw [mul_add,map_add,h,k,map_add]
  | monomial b a=>
    have iden:X (i,i)*monomial b a=monomial (b+Finsupp.single (i,i) 1) a:=by
      rw [monomial_add_single,pow_one,mul_comm]
    rw [iden,dual_monomial,dual_monomial,raise_diagonal_weight,MvPolynomial.coeff_pderiv];ring

def traceField:MatrixPoly:=X (false,false)+X (true,true)
def centerLower (Q:MatrixPoly):MatrixPoly:=pderiv (false,false) Q+pderiv (true,true) Q

theorem center_ward (ζ:ℝ)(Q P:MatrixPoly):
    polynomialDual ζ Q (traceField*P)=polynomialDual ζ (centerLower Q) P:=by
  unfold traceField centerLower;rw [add_mul,map_add,diagonal_creation,diagonal_creation,right_sum]

#print axioms measured_fischer
#print axioms center_ward
end AdS4CFT3.M2FIRankTwo
