import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic
/-! # Exact polarization of a noncommuting quadratic Gaussian source
The marked quadratic operators need not commute. An auxiliary commuting
variable records the number of insertions of each species, while every
coefficient retains the order of the matrix word inside the trace.
The result reads actual coefficients of a single finite-dimensional
source polynomial, including repeated marks and disconnected labels;
no continuum limit or choice of a log-determinant branch is made. -/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.M2QuadraticSources
open Finset Matrix MvPolynomial
variable {I V:Type*}[Fintype I][Fintype V][DecidableEq V]

def marks {n:ℕ}(w:Fin n→I):I→₀ℕ:=∑t:Fin n,Finsupp.single (w t) 1
def opWord (A:I→Matrix V V ℂ){n:ℕ}(w:Fin n→I):Matrix V V ℂ:=(List.ofFn (fun t=>A (w t))).prod
def embedOp (A:Matrix V V ℂ):Matrix V V (MvPolynomial I ℂ):=(MvPolynomial.C.mapMatrix) A
def master (A:I→Matrix V V ℂ):Matrix V V (MvPolynomial I ℂ):=∑i:I,(X i : MvPolynomial I ℂ) • embedOp (I:=I) (A i)
def tagged (A:I→Matrix V V ℂ){n:ℕ}(w:Fin n→I):Matrix V V (MvPolynomial I ℂ):=
  monomial (marks w) (1:ℂ) • embedOp (opWord A w)

theorem head_marks {n:ℕ}(i:I)(w:Fin n→I):marks (Fin.cons i w)=Finsupp.single i 1+marks w:=by
  rw [marks,Fin.sum_univ_succ];simp only [Fin.cons_zero,Fin.cons_succ,marks]

theorem head_op {n:ℕ}(A:I→Matrix V V ℂ)(i:I)(w:Fin n→I):opWord A (Fin.cons i w)=A i*opWord A w:=by
  rw [opWord,List.ofFn_succ];simp [opWord]
theorem source_prefix {n:ℕ}(A:I→Matrix V V ℂ)(i:I)(w:Fin n→I):
    ((X i : MvPolynomial I ℂ) • embedOp (I:=I) (A i))*tagged A w=tagged A (Fin.cons i w):=by
  simp only [tagged,head_marks,head_op,embedOp,map_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  congr 1
  change monomial (Finsupp.single i 1) 1*monomial (marks w) 1=_
  rw [monomial_mul,one_mul]

theorem all_words (A:I→Matrix V V ℂ)(n:ℕ):(master A)^n=∑w:Fin n→I,tagged A w:=by
  induction n with
  | zero=>
    simp only [pow_zero,Fintype.sum_unique,tagged,marks,Finset.univ_eq_empty,Finset.sum_empty,List.ofFn_zero,List.prod_nil,opWord,MvPolynomial.monomial_zero',map_one,one_smul,embedOp]
  | succ n ih=>
    rw [pow_succ',ih,master,Finset.sum_mul]
    simp only [Finset.mul_sum,source_prefix]
    let e:=Fin.consEquiv (fun _:Fin (n+1)=>I)
    have eq:=e.sum_comp (tagged A)
    rw [Fintype.sum_prod_type] at eq
    exact eq

theorem trace_embedding (A:Matrix V V ℂ):Matrix.trace (embedOp (I:=I) A)=C A.trace:=by
  exact (AddMonoidHom.map_trace (C:ℂ→+*MvPolynomial I ℂ) A).symm

theorem trace_polarized_polynomial (A:I→Matrix V V ℂ)(n:ℕ):
    ((master A)^n).trace=∑w:Fin n→I,monomial (marks w) (opWord A w).trace:=by
  rw [all_words,Matrix.trace_sum]
  apply sum_congr rfl;intro w _
  simp only [tagged,Matrix.trace_smul,trace_embedding,smul_eq_mul,mul_comm _ (C _),C_mul_monomial,mul_one]

theorem exact_source_coefficient (A:I→Matrix V V ℂ)(n:ℕ)(a:I→₀ℕ):
    AddMonoidAlgebra.coeff (((master A)^n).trace) a=
      ∑w:Fin n→I,if a=marks w then (opWord A w).trace else 0:=by
  simp only [trace_polarized_polynomial,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]

theorem multiplicity_is_count {n:ℕ}(w:Fin n→I)(i:I):
    marks w i=(univ.filter (fun j:Fin n=>w j=i)).card:=by
  simp [marks,Finsupp.single_apply,eq_comm]

def squarefree (I:Type*)[Fintype I]:I→₀ℕ:=∑i:I,Finsupp.single i 1

theorem squarefree_entry (i:I):squarefree I i=1:=by
  simp [squarefree,Finsupp.single_apply]

theorem squarefree_bijective {n:ℕ}(w:Fin n→I):marks w=squarefree I↔Function.Bijective w:=by
  constructor
  · intro h
    have singleton(i:I):(univ.filter fun j:Fin n=>w j=i).card=1:=by
      rw [←multiplicity_is_count,h,squarefree_entry]
    have unique(i:I):∃!j:Fin n,w j=i:=by
      obtain ⟨j,e⟩:=Finset.card_eq_one.mp (singleton i)
      refine ⟨j,?_,?_⟩
      · have h':j∈univ.filter fun t:Fin n=>w t=i:=by rw [e];simp
        simpa using h'
      · intro t ht;have ht':t∈univ.filter fun q:Fin n=>w q=i:=by simp [ht]
        rw [e] at ht';simpa using ht'
    exact ⟨fun a b eq=>(unique (w b)).unique eq rfl,fun i=>(unique i).exists⟩
  · rintro ⟨inj,sur⟩;ext i
    obtain ⟨j,rfl⟩:=sur i
    rw [squarefree_entry,multiplicity_is_count]
    have e:(univ.filter fun t:Fin n=>w t=w j)={j}:=by ext t;simp [inj.eq_iff]
    rw [e,Finset.card_singleton]

theorem every_multilinear_insertion (A:I→Matrix V V ℂ)(n:ℕ):
    AddMonoidAlgebra.coeff (((master A)^n).trace) (squarefree I)=
      ∑w:Fin n→I,if Function.Bijective w then (opWord A w).trace else 0:=by
  rw [exact_source_coefficient];apply sum_congr rfl;intro w _
  have e:squarefree I=marks w↔Function.Bijective w:=eq_comm.trans (squarefree_bijective w)
  simp only [e]

#print axioms all_words
#print axioms exact_source_coefficient
#print axioms every_multilinear_insertion
end AdS4CFT3.M2QuadraticSources
