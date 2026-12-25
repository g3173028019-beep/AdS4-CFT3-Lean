import AdS4CFT3.M2LocalContactSymbolBracket
/-! # Independent comparison of the ordered openings with the classical bracket
Replace each remaining ordered product in the one-contact trace
commutator by its commuting symbol, *after* taking the commutator.
This is evaluation of the displayed word expression, not a ring
homomorphism from a Heisenberg algebra to a commutative ring. It
equals the independently computed partial-derivative Poisson bracket. -/
noncomputable section
namespace AdS4CFT3.M2LocalSymbol
open Finset Matrix
variable {R I:Type*}[CommRing R][Fintype I][DecidableEq I]
/-- Forgetting the order of scalar coefficients now makes the n+1
openings of the second trace cyclically equivalent. -/
theorem abelian_cuts (y v:Matrix I I R)(n:ℕ):
    (∑r∈range (n+1),(y^r*v*y^(n-r)).trace)=(n+1) • (v*y^n).trace:=by
  have one (r:ℕ)(hr:r∈range (n+1)):(y^r*v*y^(n-r)).trace=(v*y^n).trace:=by
    have le:r≤n:=by simpa using hr
    rw [mul_assoc,Matrix.trace_mul_comm,mul_assoc,←pow_add,show n-r+r=n by omega]
  rw [Finset.sum_congr rfl one];simp

variable {n:ℕ}
def jacobianOpening (c d:Symbols n)(m:ℕ):MatrixSymbol n:=
  (m+1) • (c • (fieldMatrix false)^m-
    (d*c*((fieldMatrix false:MatrixSymbol n)^m).trace) • (1:MatrixSymbol n))

/-- This is the color kernel appearing in the microscopic trace
opening after replacing the remaining matrix fields by their symbols.
In particular the 1/N term acts only on the diagonal. -/
theorem opening_entry (c d:Symbols n)(m:ℕ)(i j:Fin n):
    jacobianOpening c d m i j=(m+1) •
      (c*((fieldMatrix false:MatrixSymbol n)^m) i j-
       (if i=j then d*c else 0)*((fieldMatrix false:MatrixSymbol n)^m).trace):=by
  by_cases h:i=j <;>simp [jacobianOpening,Matrix.one_apply,h,smul_eq_mul]

def principalCuts (c d:Symbols n)(m r:ℕ):Symbols n:=
  ∑s∈range (r+1),((fieldMatrix true:MatrixSymbol n)^s*jacobianOpening c d m*
     (fieldMatrix true:MatrixSymbol n)^(r-s)).trace

theorem microscopic_classical_match (c d:Symbols n)(m r:ℕ):
    principalCuts c d m r=poisson c d (tracePower n false (m+1)) (tracePower n true (r+1)):=by
  rw [principalCuts,abelian_cuts,classical_single_trace_bracket]
  unfold jacobianOpening bilinearColor
  rw [smul_mul_assoc,Matrix.trace_smul,sub_mul,Matrix.trace_sub,smul_mul_assoc,Matrix.trace_smul,
    smul_one_mul,Matrix.trace_smul]
  simp only [smul_eq_mul,nsmul_eq_mul,Nat.cast_mul];ring

/-- In the physical interacting color sector the polynomial symbols
carry precisely the rank-one projector with coefficient 1/N. -/
theorem rank_projected_match (h:ℝ)(m r:ℕ):
    principalCuts (MvPolynomial.C h) (MvPolynomial.C (n:ℝ)⁻¹) m r=
    poisson (MvPolynomial.C h) (MvPolynomial.C (n:ℝ)⁻¹)
      (tracePower n false (m+1)) (tracePower n true (r+1)):=
  microscopic_classical_match _ _ m r

#print axioms opening_entry
#print axioms microscopic_classical_match
end AdS4CFT3.M2LocalSymbol

