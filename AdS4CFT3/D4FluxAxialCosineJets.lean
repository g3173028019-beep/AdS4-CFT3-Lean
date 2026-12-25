import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.Tactic

/-! # The first three confluent cosine rows of the axial Spin(8) Weyl determinant

Fixing three torus angles at the identity requires the first three
coefficients of 2T_m(1+x/2), rather than plugging into a zero denominator.
The Chebyshev recursion computes the three actual derivatives divided by
the factorial, and evaluates their alternating 3-by-3 minor exactly. -/
noncomputable section
namespace AdS4CFT3.D4FluxSpinEightAxialWeyl
open Polynomial (C X)
abbrev P:=Polynomial ℚ
/-- 2 T_m((x+2)/2) rather than T_m; translating to x=0 makes jets ordinary coefficients. -/
def cosine :ℕ→P
  | 0=>2
  | 1=>X+2
  | n+2=>(X+2)*cosine (n+1)-cosine n
theorem phase {t:ℚ} (T:t≠0) (m:ℕ):(cosine m).eval (t+t⁻¹-2)=t^m+(t⁻¹)^m := by
  induction m using Nat.twoStepInduction with
  | zero=>norm_num [cosine]
  | one=>simp [cosine]
  | more n a b=>simp only [cosine,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_ofNat,a,b,pow_succ];field_simp;ring
def jet (m j:ℕ):ℚ:=if j=0 then 2 else if j=1 then (m:ℚ)^2 else (m:ℚ)^2*(m^2-1)/12
theorem const_jet (m:ℕ):(cosine m).coeff 0=2 := by
  induction m using Nat.twoStepInduction with
  | zero=>norm_num [cosine]
  | one=>norm_num [cosine]
  | more n a b=>rw [cosine,Polynomial.coeff_sub,Polynomial.mul_coeff_zero,a,b];norm_num
theorem derive (Q:P) (j:ℕ):((X+2)*Q).coeff (j+1)=Q.coeff j+2*Q.coeff (j+1) := by
  rw [add_mul,Polynomial.coeff_add,Polynomial.coeff_X_mul];simp
theorem first_jet (m:ℕ):(cosine m).coeff 1=(m:ℚ)^2 := by
  induction m using Nat.twoStepInduction with
  | zero=>norm_num [cosine,Polynomial.coeff_ofNat_succ,Polynomial.coeff_X]
  | one=>norm_num [cosine,Polynomial.coeff_ofNat_succ,Polynomial.coeff_X]
  | more n a b=>rw [cosine,Polynomial.coeff_sub,derive _ 0,const_jet,a,b];push_cast;ring
theorem second_jet (m:ℕ):(cosine m).coeff 2=(m:ℚ)^2*(m^2-1)/12 := by
  induction m using Nat.twoStepInduction with
  | zero=>norm_num [cosine,Polynomial.coeff_ofNat_succ,Polynomial.coeff_X]
  | one=>norm_num [cosine,Polynomial.coeff_ofNat_succ,Polynomial.coeff_X]
  | more n a b=>rw [cosine,Polynomial.coeff_sub,derive _ 1,first_jet,a,b];push_cast;ring
def vandermonde (u v w:ℚ):ℚ:=(u^2-v^2)*(u^2-w^2)*(v^2-w^2)
def jets (m₁ m₂ m₃:ℕ):Matrix (Fin 3) (Fin 3) ℚ:=
  !![(cosine m₁).coeff 0,(cosine m₂).coeff 0,(cosine m₃).coeff 0;
     (cosine m₁).coeff 1,(cosine m₂).coeff 1,(cosine m₃).coeff 1;
     (cosine m₁).coeff 2,(cosine m₂).coeff 2,(cosine m₃).coeff 2]
theorem confluent_minor (a b c:ℕ):(jets a b c).det= -vandermonde a b c/6 := by
  simp [jets,Matrix.det_fin_three,const_jet,first_jet,second_jet,vandermonde];ring
end AdS4CFT3.D4FluxSpinEightAxialWeyl
#print axioms AdS4CFT3.D4FluxSpinEightAxialWeyl.confluent_minor
