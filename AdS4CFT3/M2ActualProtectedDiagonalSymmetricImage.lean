import AdS4CFT3.M2ActualProtectedDiagonalElementaryTraces
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

/-! # The exact degree-n localized trace image is the whole symmetric polynomial space

The fundamental theorem of symmetric polynomials identifies
an arbitrary symmetric polynomial as an evaluated polynomial
in the N elementary symmetric variables. Every individual
actual evaluated monomial belongs to the already verified
trace image in its exact weighted sum degree. Projection to
the genuinely homogeneous component n discards precisely all
terms of other degrees and retains the same-degree terms.
Thus no dimension prediction is used in identifying the
whole image of the original finite-rank protected trace map.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2ActualProtectedDiagonalSymmetricImage
open Finset MvPolynomial
open M2ActualProtectedDiagonalTraceSpace (DiagPoly diagMap symmetricLayer original_diag_range_in_symmetric)
open M2ActualProtectedDiagonalElementaryTraces (image elementary_in_range actual_range_pow actual_range_product)
variable {N n:ℕ}

def generator (i:Fin N):DiagPoly N:=esymm (Fin N) ℂ (i.val+1)

def generatorDegree (e:Fin N→₀ℕ):ℕ:=∑i∈e.support,(i.val+1)*e i

def generatorEval:DiagPoly N→ₐ[ℂ]DiagPoly N:=aeval generator

theorem generator_monomial_in_range (e:Fin N→₀ℕ) (c:ℂ):
    generatorEval (monomial e c)∈image N (generatorDegree e):=by
  rw [generatorEval,aeval_monomial,Finsupp.prod,show algebraMap ℂ (DiagPoly N) c=C c from rfl,←smul_eq_C_mul]
  apply (image N (generatorDegree e)).smul_mem
  exact actual_range_product e.support (fun i=>generator i ^ e i)
    (fun i=>(i.val+1)*e i) (fun i _=>actual_range_pow (elementary_in_range _) _)

theorem generator_monomial_projection (e:Fin N→₀ℕ) (c:ℂ):
    homogeneousComponent n (generatorEval (monomial e c))∈image N n:=by
  have G:=generator_monomial_in_range e c
  have H:generatorEval (monomial e c)∈homogeneousSubmodule (Fin N) ℂ (generatorDegree e):=
    (original_diag_range_in_symmetric G).1
  rw [homogeneousComponent_of_mem H]
  split_ifs with E
  · rw [E]
    exact G
  · exact Submodule.zero_mem _

theorem actual_symmetric_homogeneous_in_range {p:DiagPoly N} (P:p∈symmetricLayer N n):
    p∈image N n:=by
  let S:symmetricSubalgebra (Fin N) ℂ:=⟨p,P.2⟩
  let E:=esymmAlgEquiv (Fin N) ℂ (Fintype.card_fin N)
  let q:DiagPoly N:=E.symm S
  have Q:generatorEval q=p:=by
    have H:=congrArg Subtype.val (E.apply_symm_apply S)
    change (esymmAlgEquiv (Fin N) ℂ (Fintype.card_fin N) q).val=p at H
    rw [esymmAlgEquiv_apply,esymmAlgHom_apply] at H
    exact H
  have A:p=∑e∈q.support,generatorEval (monomial e (q.coeff e)):=by
    rw [←Q]
    conv_lhs => rw [q.as_sum]
    rw [map_sum]
  have W:p=homogeneousComponent n p:=(homogeneousComponent_eq_self P.1).symm
  rw [W,A,map_sum]
  apply Submodule.sum_mem
  intro e _
  exact generator_monomial_projection e _

theorem actual_full_symmetric_diagonal_range (N n:ℕ):
    LinearMap.range (diagMap N n)=symmetricLayer N n:=
  le_antisymm original_diag_range_in_symmetric (fun _ P=>actual_symmetric_homogeneous_in_range P)

end M2ActualProtectedDiagonalSymmetricImage
#print axioms AdS4CFT3.M2ActualProtectedDiagonalSymmetricImage.actual_full_symmetric_diagonal_range
