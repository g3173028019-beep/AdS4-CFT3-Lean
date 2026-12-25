import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.GroupWithZero.Associated
import Mathlib.Tactic

/-! # Exact finite-rank diagonal divisibility in holomorphic eigenvalue space

Coincidence of two effective magnetic eigenvariables is an honest
prime divisor in the polynomial coordinate ring. The collapse map,
rather than division on the dense generic orbit, detects its entire
principal ideal. Distinct unordered pairs give relatively prime
diagonal factors, including at simultaneous multiple coincidences. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualEigenvalueDiagonalFactors
open MvPolynomial
abbrev P (N:ℕ):=MvPolynomial (Fin N) ℂ
def merge {N:ℕ} (i j l:Fin N):Fin N:=if l=j then i else l
def collapse {N:ℕ} (i j:Fin N):P N→ₐ[ℂ] P N:=
  aeval (fun l=>X (merge i j l))
def factor {N:ℕ} (i j:Fin N):P N:=X j-X i
theorem collapse_X {N:ℕ} (i j l:Fin N):collapse i j (X l)=X (merge i j l):=by
  simp [collapse]
theorem collapse_factor {N:ℕ} {i j:Fin N} (h:i≠j):
    collapse i j (factor i j)=0:=by
  simp [factor,map_sub,collapse_X,merge,h]
theorem factor_nonzero {N:ℕ} {i j:Fin N} (h:i≠j):factor i j≠0:=by
  intro z;apply h
  exact MvPolynomial.X_injective (R:=ℂ) ((sub_eq_zero.mp z).symm)
/-- Exact kernel of the operation of merging two eigenvalue coordinates. -/
theorem collapse_iff {N:ℕ} {i j:Fin N} (h:i≠j) (p:P N):
    collapse i j p=0 ↔ factor i j ∣ p:=by
  constructor
  · intro z
    have H:=MvPolynomial.dvd_aeval_sub_of_forall_dvd_sub p
      (a:=factor i j) (f:=X) (g:=fun l=>X (merge i j l))
      (fun l=>by by_cases E:l=j <;> simp [merge,E,factor])
    change factor i j ∣ aeval X p-collapse i j p at H
    simpa [aeval_X_left_apply,z] using H
  · rintro ⟨v,rfl⟩;simp [collapse_factor h]
theorem factor_prime {N:ℕ} {i j:Fin N} (h:i≠j):Prime (factor i j):=by
  refine ⟨factor_nonzero h,?_,?_⟩
  · intro U
    have V:=U.map (collapse i j)
    rw [collapse_factor h] at V
    exact not_isUnit_zero V
  · intro p q d
    have z:collapse i j p * collapse i j q=0:=by
      rw [←map_mul];exact (collapse_iff h _).mpr d
    rcases mul_eq_zero.mp z with e|e
    · exact Or.inl ((collapse_iff h _).mp e)
    · exact Or.inr ((collapse_iff h _).mp e)
/-- A collision map identifies just the two named coordinates. -/
theorem merge_equality {N:ℕ} {i j l t:Fin N} (h:i≠j) :
    merge i j l = merge i j t ↔ l=t ∨ (l=i ∧ t=j) ∨ (l=j ∧ t=i) :=by
  by_cases E:l=j <;> by_cases F:t=j <;> simp_all [merge] <;> aesop
theorem different_factor_not_dvd {N:ℕ} {i j l t:Fin N} (h:i<j) (g:l<t)
    (d:(i,j)≠(l,t)):¬factor i j ∣ factor l t :=by
  intro H
  have z:collapse i j (factor l t)=0:=(collapse_iff h.ne _).mpr H
  rw [factor,map_sub,collapse_X,collapse_X,sub_eq_zero] at z
  have M:=MvPolynomial.X_injective (R:=ℂ) z
  rcases (merge_equality h.ne).mp M with e|⟨e,f⟩|⟨e,f⟩
  · exact g.ne e.symm
  · subst t;subst l;exact lt_asymm h g
  · exact d (Prod.ext f.symm e.symm)
theorem different_factor_relPrime {N:ℕ} {i j l t:Fin N} (h:i<j) (g:l<t)
    (d:(i,j)≠(l,t)):IsRelPrime (factor i j) (factor l t):=
  ((factor_prime h.ne).irreducible.isRelPrime_iff_not_dvd).mpr
    (different_factor_not_dvd h g d)
abbrev Diagonal (N:ℕ):={p:Fin N × Fin N // p.1<p.2}
def diagonalProduct (N:ℕ):P N:=∏p:Diagonal N,factor p.val.1 p.val.2
theorem diagonalProduct_dvd {N:ℕ} (p:P N)
    (h:∀i j:Fin N,i<j→collapse i j p=0):diagonalProduct N ∣ p:=by
  apply Fintype.prod_dvd_of_isRelPrime
  · intro a b ne
    exact different_factor_relPrime a.property b.property (fun e=>ne (Subtype.ext e))
  · intro a;exact (collapse_iff a.property.ne _).mp (h _ _ a.property)
theorem diagonalProduct_nonzero (N:ℕ):diagonalProduct N≠0:=by
  exact Finset.prod_ne_zero_iff.mpr (fun a _=>factor_nonzero a.property.ne)
end AdS4CFT3.D4FluxActualEigenvalueDiagonalFactors
#print axioms AdS4CFT3.D4FluxActualEigenvalueDiagonalFactors.collapse_iff
#print axioms AdS4CFT3.D4FluxActualEigenvalueDiagonalFactors.diagonalProduct_dvd
