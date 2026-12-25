import AdS4CFT3.M2RankTwoHolomorphicTraceBasis
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Dimension.Constructions
/-! # Exact rank-two holomorphic trace-state dimensions
For each letter number n, take Tr(A)^(n−2j) det(A)^j with 0≤j≤⌊n/2⌋.
A single polynomial family of companion matrices has Tr=1 and det=z,
so every coefficient is read by a different power of z. Together with
the homogeneous Cayley-Hamilton spanning theorem, this computes the
ordinary protected trace-state count without a stable-rank assumption. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2RankTwoHolomorphicTrace
open Finset
abbrev FieldPoly:=MvPolynomial (Bool×Bool) ℂ

def genericMatrix:Mat FieldPoly:=
  !![MvPolynomial.X (false,false),MvPolynomial.X (false,true);
     MvPolynomial.X (true,false),MvPolynomial.X (true,true)]
def companionValue:Bool×Bool→Polynomial ℂ
  | (false,false)=>1
  | (false,true)=> -Polynomial.X
  | (true,false)=>1
  | (true,true)=>0
def companion:FieldPoly→ₐ[ℂ]Polynomial ℂ:=MvPolynomial.aeval companionValue

theorem companion_invariants:companion genericMatrix.trace=1 ∧ companion genericMatrix.det=Polynomial.X:=by
  simp [companion,companionValue,genericMatrix,Matrix.trace,Matrix.det_fin_two,Fin.sum_univ_two]

abbrev Block (n:ℕ):=Fin (n/2+1)
def canonical (n:ℕ)(j:Block n):FieldPoly:=resolved genericMatrix (n-2*j.val) j.val

theorem companion_reads_basis (n:ℕ)(j:Block n):
    companion (canonical n j)=Polynomial.X^j.val:=by
  simp [canonical,resolved,companion_invariants.1,companion_invariants.2]

theorem companion_coefficient (n:ℕ)(q:Block n→ℂ)(j:Block n):
    (companion (∑k:Block n,q k • canonical n k)).coeff j.val=q j:=by
  rw [map_sum,Polynomial.finsetSum_coeff]
  simp_rw [map_smul,companion_reads_basis,Polynomial.coeff_smul,Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ h;have ne:j.val≠k.val:=fun e=>h (Fin.ext e.symm)
    simp [ne]
  · simp

theorem protected_basis_independent (n:ℕ):LinearIndependent ℂ (canonical n):=by
  apply Fintype.linearIndependent_iff.mpr;intro q h j
  rw [←companion_coefficient n q j,h,map_zero];simp

theorem resolved_is_basis_span (n:ℕ):resolvedGrade genericMatrix n=Submodule.span ℂ (Set.range (canonical n)):=by
  unfold resolvedGrade;congr 1;ext v;constructor
  · rintro ⟨a,b,e,rfl⟩
    have small:b<n/2+1:=by omega
    refine ⟨⟨b,small⟩,?_⟩
    change resolved genericMatrix (n-2*b) b=resolved genericMatrix a b
    rw [show n-2*b=a by omega]
  · rintro ⟨j,rfl⟩
    exact ⟨n-2*j.val,j.val,by have h:=j.isLt;omega,rfl⟩

theorem exact_holomorphic_dimension (n:ℕ):Module.finrank ℂ (traceGrade genericMatrix n)=n/2+1:=by
  rw [exact_trace_grade,resolved_is_basis_span,finrank_span_eq_card (protected_basis_independent n)]
  exact Fintype.card_fin _

#print axioms protected_basis_independent
#print axioms exact_holomorphic_dimension
end AdS4CFT3.M2RankTwoHolomorphicTrace
