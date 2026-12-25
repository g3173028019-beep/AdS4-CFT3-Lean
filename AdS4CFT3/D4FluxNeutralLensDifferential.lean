import AdS4CFT3.D4FluxNeutralLensToeplitzKernel
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! # The measured neutral angular kernel is an honest polynomial derivative

The q+4 in the angular integral multiplies a genuine U(4) matrix
generator zⱼ∂ᵢ, *plus the trace contribution*. The latter arises
when contraction hits the extra zⱼ rather than an input oscillator.
No contraction may differentiate an empty occupation; the zero
occupation and q=0 cases are included without negative exponents. -/
noncomputable section
namespace AdS4CFT3.D4FluxNeutralLensDifferential
open MeasureTheory Gravity ABJM
open scoped ComplexConjugate
open HarmonicNorm (Row atom weight weight_add weight_atom lensMon lensProbability moment)
open D4FluxNeutralLensToeplitzKernel (neutral kernel_weight)
open MvPolynomial (X pderiv)
def transfer (a:Row) (i j:Fin 4):Row:=a-atom i+atom j
def response (a b:Row) (i j:Fin 4):ℂ:=if transfer a i j=b then (a i:ℂ) else 0
def contact (a b:Row) (i j:Fin 4):ℂ:=if i=j ∧ a=b then 1 else 0
theorem conserved {a:Row} {i j:Fin 4} (H:0<a i): transfer a i j+atom i=a+atom j := by
  funext u;by_cases e:u=i
  · subst u;change (a i-atom i i)+atom j i+atom i i=a i+atom j i
    have I:atom i i=1:=by simp [atom]
    rw [I];omega
  · simp [transfer,atom,e]
theorem move_iff {a b:Row} {i j:Fin 4} (H:0<a i):
    a+atom j=b+atom i ↔ transfer a i j=b := by rw [←conserved H,add_left_inj]
theorem quantum {a:Row} {i j:Fin 4} (H:0<a i):weight (transfer a i j)=weight a := by
  have eq:=congrArg weight (conserved (j:=j) H)
  simp only [weight_add,weight_atom,Nat.add_left_inj] at eq
  exact eq
theorem scale {k:ℕ} [NeZero k] (a b:Row) (A:k∣weight a) (B:k∣weight b) (i j:Fin 4):
    ((weight b:ℂ)+4)*(∫x,neutral k i j x*lensMon a A x*conj (lensMon b B x) ∂lensProbability k)=
    (response a b i j+contact a b i j)*(moment b:ℂ) := by
  rw [kernel_weight];by_cases E:a+atom j=b+atom i
  · rw [if_pos E]
    have ai:=congrFun E i
    by_cases Q:i=j
    · subst j;have I:a=b:=add_right_cancel E;subst b
      by_cases H:0<a i
      · have R:transfer a i i=a:=(move_iff H).mp rfl
        simp [response,contact,R]
      · have z:a i=0:=by omega
        simp [response,contact,z]
    · have V:a i=b i+1:=by simpa [atom,Q] using ai
      have H:0<a i:=by omega
      rw [response,if_pos ((move_iff H).mp E)];simp [contact,Q,V]
  · rw [if_neg E]
    have C:¬(i=j ∧ a=b):=by rintro ⟨rfl,rfl⟩;exact E rfl
    rw [contact,if_neg C,add_zero]
    by_cases H:0<a i
    · rw [response,if_neg (fun f=>E ((move_iff H).mpr f)),zero_mul]
    · have z:a i=0:=by omega
      simp [response,z]
abbrev Ex:=Fin 4→₀ℕ
def exponent (a:Row):Ex:=Finsupp.equivFunOnFinite.symm a
theorem exponent_injective:Function.Injective exponent:=Finsupp.equivFunOnFinite.symm.injective
def basisPoly (a:Row):Coordinates:=MvPolynomial.monomial (exponent a) 1
theorem monomial_action (a:Row) (i j:Fin 4):
    X j*pderiv i (basisPoly a)=MvPolynomial.monomial (exponent (transfer a i j)) (a i:ℂ) := by
  have E:Finsupp.single j 1+(exponent a-Finsupp.single i 1)=exponent (transfer a i j):=by
    ext h
    change Finsupp.single j 1 h+(a h-Finsupp.single i 1 h)=(a h-atom i h)+atom j h
    simp [Finsupp.single_apply,atom,add_comm]
  rw [basisPoly,MvPolynomial.pderiv_monomial,MvPolynomial.X,MvPolynomial.monomial_mul_monomial,one_mul,one_mul,E];rfl
theorem matrix_entry (a b:Row) (i j:Fin 4):
    (X j*pderiv i (basisPoly a)).coeff (exponent b)=response a b i j := by
  rw [monomial_action,MvPolynomial.coeff_monomial];simp [exponent_injective.eq_iff,response,eq_comm]
def generator (M:ColorMatrix 4) (P:Coordinates):Coordinates:=∑i,∑j,MvPolynomial.C (M i j)*(X j*pderiv i P)
def withTrace (M:ColorMatrix 4) (P:Coordinates):Coordinates:=generator M P+MvPolynomial.C (Matrix.trace M)*P
theorem generator_coeff (M:ColorMatrix 4) (a b:Row):
    (generator M (basisPoly a)).coeff (exponent b)=∑i,∑j,M i j*response a b i j := by
  simp [generator,MvPolynomial.coeff_C_mul,matrix_entry]
theorem trace_free (M:ColorMatrix 4) (T:Matrix.trace M=0) (P:Coordinates):withTrace M P=generator M P := by simp [withTrace,T]
theorem coordinate_degree (a:Row):(exponent a).degree=weight a := by
  rw [Finsupp.degree_eq_sum];rfl
theorem degree_preserved {q:ℕ} {P:Coordinates} (H:P.IsHomogeneous q) (i j:Fin 4): (X j*pderiv i P).IsHomogeneous q := by
  cases q with
  | zero=>
    rw [←MvPolynomial.totalDegree_zero_iff_isHomogeneous,MvPolynomial.totalDegree_eq_zero_iff_eq_C] at H
    rw [H,MvPolynomial.pderiv_C,mul_zero]
    exact MvPolynomial.isHomogeneous_zero (Fin 4) ℂ 0
  | succ n=>
    have D: (pderiv i P).IsHomogeneous n:=by simpa using H.pderiv (i:=i)
    simpa [Nat.add_comm] using (MvPolynomial.isHomogeneous_X ℂ j).mul D
end AdS4CFT3.D4FluxNeutralLensDifferential
#print axioms AdS4CFT3.D4FluxNeutralLensDifferential.scale
#print axioms AdS4CFT3.D4FluxNeutralLensDifferential.matrix_entry
