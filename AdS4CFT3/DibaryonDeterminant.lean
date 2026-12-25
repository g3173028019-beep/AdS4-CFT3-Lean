import AdS4CFT3.DibaryonBerryFlux
import AdS4CFT3.ABJM
/-! Finite-rank boundary dibaryons without assuming their degeneracy:
the actual determinant of a polarized four-flavor matrix has degree N.
Explicit diagonal matrix fields separate every flavor-occupation
coefficient from every other one. This proves linear independence as
functions, stronger than merely counting formal polarization labels. -/
noncomputable section
namespace AdS4CFT3.DibaryonDeterminant
open MvPolynomial Matrix Module
open scoped BigOperators
abbrev R:=MvPolynomial (Fin 4) ℂ
abbrev Fields (N:ℕ):=Fin 4→Matrix (Fin N) (Fin N) ℂ
abbrev Weight (N:ℕ):={d:Fin 4→₀ ℕ // d.degree=N}
def matrixPol {N:ℕ} (A:Fields N):Matrix (Fin N) (Fin N) R:=fun i j=>∑ f:Fin 4,C (A f i j)*X f
def detPol {N:ℕ} (A:Fields N):R:=(matrixPol A).det
theorem entry_hom {N:ℕ} (A:Fields N) (i j:Fin N):IsHomogeneous (matrixPol A i j) 1:=
  IsHomogeneous.sum _ _ _ (fun f _=>isHomogeneous_C_mul_X _ f)
theorem degree {N:ℕ} (A:Fields N):IsHomogeneous (detPol A) N:=by
  rw [detPol,Matrix.det_apply'];apply IsHomogeneous.sum;intro s _
  have h:IsHomogeneous (∏i:Fin N,matrixPol A (s i) i) N:=by simpa using IsHomogeneous.prod Finset.univ (fun i=>matrixPol A (s i) i) (fun _=>1) (fun i _=>entry_hom A _ i)
  by_cases p:Equiv.Perm.sign s=1
  · simpa [p] using h
  · have neg:Equiv.Perm.sign s= -1:=(Int.units_eq_one_or _).resolve_left p
    simpa [neg] using h.neg
def matrixAt {N:ℕ} (A:Fields N) (p:Fin 4→ℂ):Matrix (Fin N) (Fin N) ℂ:=fun i j=>∑f,p f*A f i j
theorem evaluate {N:ℕ} (A:Fields N) (p:Fin 4→ℂ):eval p (detPol A)=(matrixAt A p).det:=by
  rw [detPol,RingHom.map_det];congr 1;ext i j;simp [matrixPol,matrixAt,mul_comm]
def slots {N:ℕ} (d:Weight N):Fin N ≃ Σ f:Fin 4,Fin (d.val f):=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_sigma];simp only [Fintype.card_fin];exact d.property.symm.trans (Finsupp.degree_eq_sum d.val))
def sample {N:ℕ} (d:Weight N):Fields N:=fun f=>Matrix.diagonal fun i=>if (slots d i).1=f then 1 else 0
theorem sampled {N:ℕ} (d:Weight N):detPol (sample d)=monomial d.val 1:=by
  classical
  have E:matrixPol (sample d)=Matrix.diagonal (fun i=>X (R:=ℂ) (slots d i).1):=by
    ext i j;by_cases e:i=j
    · subst j;simp [sample,matrixPol,Matrix.diagonal_apply,apply_ite]
    · simp [e,sample,matrixPol,Matrix.diagonal_apply]
  rw [detPol,E,det_diagonal,(slots d).prod_comp (fun i=>X (R:=ℂ) i.1),Fintype.prod_sigma]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [monomial_eq,map_one,one_mul,Finsupp.prod_fintype _ _ (by simp)]
def operator {N:ℕ} (d:Weight N):Fields N→ℂ:=fun A=>(detPol A).coeff d.val
theorem delta {N:ℕ} (d b:Weight N):operator d (sample b)=if b=d then 1 else 0:=by
  classical
  rw [operator,sampled,coeff_monomial];simp [Subtype.ext_iff,eq_comm]
theorem independence (N:ℕ):LinearIndependent ℂ (operator (N:=N)):=by
  classical
  apply linearIndependent_iff'.2;intro s c h i hi
  have e:=congrFun h (sample i);simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,delta,smul_eq_mul,mul_ite,mul_one,mul_zero] at e
  simpa [hi] using e
def sector (N:ℕ):Submodule ℂ (Fields N→ℂ):=Submodule.span ℂ (Set.range (operator (N:=N)))
theorem degeneracy (N:ℕ):finrank ℂ (sector N)=(N+3).choose 3:=by
  classical
  let e:Sym (Fin 4) N ≃ Weight N:=Sym.equivNatSum (Fin 4) N
  letI:Fintype (Weight N):=Fintype.ofEquiv _ e
  rw [sector,finrank_span_eq_card (independence N),←Fintype.card_congr e,Sym.card_sym_eq_choose,Fintype.card_fin,show 4+N-1=N+3 by omega]
  exact (Nat.choose_symm (n:=N+3) (k:=N) (by omega)).symm.trans (by congr 1;omega)
theorem brane_boundary {k N:ℕ} [NeZero k] (v:TypeIIAScales.Data k N):
    DibaryonBerryFlux.chern v=N ∧
    finrank ℂ (sector N)=finrank ℂ (homogeneousSubmodule (Fin 4) ℂ N):=by
  exact ⟨DibaryonBerryFlux.chern_number v,(degeneracy N).trans (ABJM.four_variable_homogeneous_rank N).symm⟩
end AdS4CFT3.DibaryonDeterminant
#print axioms AdS4CFT3.DibaryonDeterminant.degree
#print axioms AdS4CFT3.DibaryonDeterminant.independence
#print axioms AdS4CFT3.DibaryonDeterminant.brane_boundary
