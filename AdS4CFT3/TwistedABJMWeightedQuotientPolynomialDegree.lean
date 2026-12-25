import AdS4CFT3.TwistedABJMUniformQuotientCount
import Mathlib.Algebra.MvPolynomial.CommRing
/-! # Weighted coefficient degree bound for monic characteristic division

A polynomial in the characteristic variable X, whose
coefficients are multivariate Cartan coefficient
polynomials, carries a mixed degree budget B when
every nonzero coefficient of X^i has totalDegree+i≤B.
Multiplication adds budgets; addition and subtraction
take their maximum. A monic polynomial of degree n
whose own coefficient budget is n may be used as a
divisor without increasing the mixed degree budget
of the numerator: each genuine monic leading-term
subtraction satisfies the same bound.

This establishes a rigorous polynomial growth bound
on the actual symmetric quotient row degrees, needed
to estimate the entire all-genus active-spectrum
entropy in the same physical coordinate chart. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Polynomial Finset MvPolynomial
variable {σ:Type*}

def MixedCoeffDegreeBudget(B:ℕ)(p:Polynomial (MvPolynomial σ ℂ)):Prop:=
  ∀i:ℕ,p.coeff i≠0→(p.coeff i).totalDegree+i≤B

theorem mixed_budget_coeff_degree {B:ℕ}{p:Polynomial (MvPolynomial σ ℂ)}(H:MixedCoeffDegreeBudget B p)(i:ℕ):
    (p.coeff i).totalDegree≤B-i:=by
  by_cases E:p.coeff i=0
  · simp [E]
  · have A:=H i E
    omega

theorem mixed_budget_mono {B C:ℕ}{p:Polynomial (MvPolynomial σ ℂ)}
    (H:MixedCoeffDegreeBudget B p)(L:B≤C):MixedCoeffDegreeBudget C p:=
  fun i hi=>(H i hi).trans L

theorem mixed_budget_zero(B:ℕ):MixedCoeffDegreeBudget (σ:=σ) B 0:=by
  intro i H
  simp at H

theorem mixed_budget_add {B:ℕ}{p q:Polynomial (MvPolynomial σ ℂ)}
    (P:MixedCoeffDegreeBudget B p)(Q:MixedCoeffDegreeBudget B q):MixedCoeffDegreeBudget B (p+q):=by
  intro i H
  rw [coeff_add] at H ⊢
  have I:i≤B:=by
    by_cases A:p.coeff i=0
    · rw [A,zero_add] at H
      have E:=Q i H
      omega
    · have E:=P i A
      omega
  have A:=mixed_budget_coeff_degree P i
  have D:=mixed_budget_coeff_degree Q i
  have E:((p.coeff i)+(q.coeff i)).totalDegree≤B-i:=
    (totalDegree_add _ _).trans (max_le A D)
  omega

theorem mixed_budget_sub {B:ℕ}{p q:Polynomial (MvPolynomial σ ℂ)}
    (P:MixedCoeffDegreeBudget B p)(Q:MixedCoeffDegreeBudget B q):MixedCoeffDegreeBudget B (p-q):=by
  intro i H
  rw [coeff_sub] at H ⊢
  have I:i≤B:=by
    by_cases A:p.coeff i=0
    · rw [A,zero_sub,neg_ne_zero] at H
      have E:=Q i H
      omega
    · have E:=P i A
      omega
  have A:=mixed_budget_coeff_degree P i
  have D:=mixed_budget_coeff_degree Q i
  have E:((p.coeff i)-(q.coeff i)).totalDegree≤B-i:=
    (totalDegree_sub _ _).trans (max_le A D)
  omega

theorem mixed_budget_finset_sum {J:Type*}(s:Finset J)(f:J→Polynomial (MvPolynomial σ ℂ))(B:ℕ)
    (H:∀j∈s,MixedCoeffDegreeBudget B (f j)):MixedCoeffDegreeBudget B (∑j∈s,f j):=by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty];exact mixed_budget_zero _
  | insert a s h ih =>
    rw [sum_insert h]
    exact mixed_budget_add (H a (mem_insert_self a s)) (ih (fun j hj=>H j (mem_insert_of_mem hj)))

theorem mixed_budget_monomial(i:ℕ)(c:MvPolynomial σ ℂ):
    MixedCoeffDegreeBudget (c.totalDegree+i) (Polynomial.monomial i c):=by
  intro j H
  rw [Polynomial.coeff_monomial_apply] at H ⊢
  by_cases E:j=i
  · subst j;simp
  · simp [E] at H

theorem mixed_budget_C(c:MvPolynomial σ ℂ):
    MixedCoeffDegreeBudget c.totalDegree (Polynomial.C c):=by
  simpa only [monomial_zero_left,add_zero] using mixed_budget_monomial (σ:=σ) 0 c

theorem mixed_budget_X:MixedCoeffDegreeBudget (σ:=σ) 1 Polynomial.X:=by
  simpa only [totalDegree_one,zero_add,Polynomial.monomial_one_one_eq_X] using mixed_budget_monomial (σ:=σ) 1 (1:MvPolynomial σ ℂ)

theorem mixed_budget_mul {B C:ℕ}{p q:Polynomial (MvPolynomial σ ℂ)}
    (P:MixedCoeffDegreeBudget B p)(Q:MixedCoeffDegreeBudget C q):
    MixedCoeffDegreeBudget (B+C) (p*q):=by
  intro i H
  rw [Polynomial.coeff_mul] at H ⊢
  obtain ⟨⟨a,b⟩,ab,E⟩:=exists_ne_zero_of_sum_ne_zero H
  have I:a+b=i:=Finset.mem_antidiagonal.mp ab
  have pa:=P a (left_ne_zero_of_mul E)
  have qb:=Q b (right_ne_zero_of_mul E)
  have II:i≤B+C:=by omega
  have D:(∑v∈Finset.antidiagonal i,p.coeff v.1*q.coeff v.2).totalDegree≤B+C-i:=by
    apply totalDegree_finsetSum_le
    intro v hv
    have V:v.1+v.2=i:=Finset.mem_antidiagonal.mp hv
    by_cases Z:p.coeff v.1*q.coeff v.2=0
    · simp [Z]
    · have A:=P v.1 (left_ne_zero_of_mul Z)
      have D:=Q v.2 (right_ne_zero_of_mul Z)
      have E:=totalDegree_mul (p.coeff v.1) (q.coeff v.2)
      omega
  omega

theorem mixed_budget_pow {B:ℕ}{p:Polynomial (MvPolynomial σ ℂ)}(P:MixedCoeffDegreeBudget B p)(m:ℕ):
    MixedCoeffDegreeBudget (B*m) (p^m):=by
  induction m with
  | zero =>
    simpa only [mul_zero,pow_zero,Polynomial.C_1,totalDegree_one] using mixed_budget_C (1:MvPolynomial σ ℂ)
  | succ m ih =>
    rw [pow_succ,Nat.mul_succ]
    exact mixed_budget_mul ih P

theorem mixed_budget_comp_linear {B:ℕ}{p:Polynomial (MvPolynomial σ ℂ)}(P:MixedCoeffDegreeBudget B p)
    (c:MvPolynomial σ ℂ)(D:c.totalDegree=0):
    MixedCoeffDegreeBudget B (p.comp (Polynomial.C c*Polynomial.X)):=by
  have Q:MixedCoeffDegreeBudget 1 (Polynomial.C c*Polynomial.X):=by
    simpa only [D,zero_add] using mixed_budget_mul (mixed_budget_C c) mixed_budget_X
  rw [comp_eq_sum_left,Polynomial.sum_def]
  apply mixed_budget_finset_sum
  intro i hi
  have Pd:=P i (mem_support_iff.mp hi)
  apply mixed_budget_mono (mixed_budget_mul (mixed_budget_C _) (mixed_budget_pow Q i))
  simpa only [one_mul] using Pd

theorem mixed_budget_monic_remainder {B:ℕ}{p q:Polynomial (MvPolynomial σ ℂ)}
    (Q:q.Monic)(Hq:MixedCoeffDegreeBudget q.natDegree q)(Hp:MixedCoeffDegreeBudget B p):
    MixedCoeffDegreeBudget B (p%ₘq):=by
  generalize hn:p.natDegree=m
  induction m using Nat.strongRecOn generalizing p with
  | ind m ih =>
    by_cases Z:p=0
    · rw [Z,zero_modByMonic]
      exact mixed_budget_zero _
    by_cases D:degree p<degree q
    · rw [(modByMonic_eq_self_iff Q).mpr D]
      exact Hp
    have deg:degree q≤degree p:=le_of_not_gt D
    have nd:q.natDegree≤p.natDegree:=natDegree_le_natDegree deg
    let w:=Polynomial.monomial (p.natDegree-q.natDegree) p.leadingCoeff
    let p':=p-q*w
    have lc:p.leadingCoeff≠0:=leadingCoeff_ne_zero.mpr Z
    have L:p.leadingCoeff.totalDegree+p.natDegree≤B:=Hp p.natDegree lc
    have W:MixedCoeffDegreeBudget B (q*w):=by
      apply mixed_budget_mono (mixed_budget_mul Hq (mixed_budget_monomial _ _))
      omega
    have R:MixedCoeffDegreeBudget B p':=mixed_budget_sub Hp W
    have E:p%ₘq=p'%ₘq:=by
      apply modByMonic_eq_of_dvd_sub Q
      exact ⟨w,by unfold p';ring⟩
    rw [E]
    by_cases Z':p'=0
    · rw [Z',zero_modByMonic]
      exact mixed_budget_zero _
    have A:degree p'<degree p:=by
      unfold p' w
      rw [←Polynomial.C_mul_X_pow_eq_monomial]
      exact div_wf_lemma ⟨deg,Z⟩ Q
    have M:p'.natDegree<m:=by
      rw [←hn]
      exact natDegree_lt_natDegree Z' A
    exact ih p'.natDegree M R rfl

#print axioms mixed_budget_mul
#print axioms mixed_budget_comp_linear
#print axioms mixed_budget_monic_remainder
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
