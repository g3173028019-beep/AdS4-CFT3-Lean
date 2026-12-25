import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Umegaki relative entropy of a regulated unitary displacement

In the vacuum modular eigenbasis, the two faithful density matrices are
D=diag(p) and UDU†. Their logarithms are diag(log p) and its conjugate,
respectively. The following formulas calculate the matrix trace,
including noncommuting U; the off-diagonal transition strengths are
|U_{ij}|². No assumption that relative entropy or the modular energy
difference is positive is needed. The normalization Σp=1 is used for
the density-matrix interpretation, not for the algebraic inequality.
-/
noncomputable section
open Real Matrix ComplexConjugate
namespace AdS4CFT3.WeylRelative
variable {n : Type*} [Fintype n] [DecidableEq n]

def diagR (p : n→ℝ) : Matrix n n ℂ := diagonal (fun i=>(p i : ℂ))
def moved (U D : Matrix n n ℂ) := U*D*U.conjTranspose
def logP (p : n→ℝ) := fun i=>Real.log (p i)
def traceRelative (p : n→ℝ) (U : Matrix n n ℂ) :=
  (trace (moved U (diagR p)*(moved U (diagR (logP p))-diagR (logP p)))).re
def modularShift (p : n→ℝ) (U : Matrix n n ℂ) :=
  -(trace (moved U (diagR p)*diagR (logP p))).re+(trace (diagR p*diagR (logP p))).re
def entry (U : Matrix n n ℂ) (i j : n) := Complex.normSq (U i j)
def spectralSum (p : n→ℝ) (U : Matrix n n ℂ) :=
  ∑i,∑j,entry U i j*p j*(Real.log (p j)-Real.log (p i))
def atom (x y : ℝ) := x*Real.log (x/y)-x+y

theorem trace_moved_product (U A B : Matrix n n ℂ) (unit : U.conjTranspose*U=1) :
    trace (moved U A*moved U B)=trace (A*B) := by
  unfold moved
  calc _=trace (U*(A*(U.conjTranspose*U)*B)*U.conjTranspose) := by congr 1; noncomm_ring
       _=trace ((U*(A*B))*U.conjTranspose) := by rw [unit]; simp
       _=trace ((U.conjTranspose*U)*(A*B)) := by rw [trace_mul_comm (U*(A*B)) U.conjTranspose,←Matrix.mul_assoc]
       _=_ := by rw [unit,one_mul]

theorem exact_modular_shift (p : n→ℝ) (U : Matrix n n ℂ) (unit : U.conjTranspose*U=1) :
    traceRelative p U=modularShift p U := by
  unfold traceRelative modularShift
  rw [mul_sub,Matrix.trace_sub,Complex.sub_re,trace_moved_product U _ _ unit]; ring

theorem weighted_row (U : Matrix n n ℂ) (unit : U*U.conjTranspose=1) (i : n) :
    ∑j,entry U i j=1 := by
  have E:=congrArg (fun A:Matrix n n ℂ=>(A i i).re) unit
  simpa [entry,Matrix.mul_apply,Complex.re_sum,Complex.mul_re,Complex.star_def,Complex.normSq_apply] using E

theorem weighted_column (U : Matrix n n ℂ) (unit : U.conjTranspose*U=1) (j : n) :
    ∑i,entry U i j=1 := by
  have E:=congrArg (fun A:Matrix n n ℂ=>(A j j).re) unit
  simpa [entry,Matrix.mul_apply,Complex.re_sum,Complex.mul_re,Complex.star_def,Complex.normSq_apply] using E

theorem moved_diagonal (p : n→ℝ) (U : Matrix n n ℂ) (i : n) :
    (moved U (diagR p) i i).re=∑j,entry U i j*p j := by
  simp [moved,Matrix.mul_apply,diagR,diagonal_apply,Complex.re_sum,Complex.mul_re,Complex.mul_im,
    Complex.star_def,entry,Complex.normSq_apply,Finset.sum_ite_irrel]
  apply Finset.sum_congr rfl; intro j _; ring

theorem trace_against_diagonal (V : Matrix n n ℂ) (q : n→ℝ) :
    (trace (V*diagR q)).re=∑i,(V i i).re*q i := by
  simp [Matrix.trace,Matrix.diag,diagR,Matrix.mul_apply,diagonal_apply,Complex.re_sum,
    Complex.mul_re,Finset.sum_ite_irrel]

theorem trace_formula (p : n→ℝ) (U : Matrix n n ℂ) (unit : U.conjTranspose*U=1) :
    traceRelative p U=spectralSum p U := by
  rw [exact_modular_shift p U unit]; unfold modularShift spectralSum
  rw [trace_against_diagonal,trace_against_diagonal]
  simp_rw [moved_diagonal]
  have col : (∑j,p j*Real.log (p j))=∑i,∑j,entry U i j*p j*Real.log (p j) := by
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
    simp only [←Finset.sum_mul,weighted_column U unit,one_mul]
  simp only [diagR,diagonal_apply_eq,Complex.ofReal_re,logP]
  rw [col]; simp_rw [Finset.sum_mul,mul_sub,Finset.sum_sub_distrib]; ring

theorem atom_nonneg {x y : ℝ} (xp : 0<x) (yp : 0<y) : 0≤atom x y := by
  have J:=mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos yp xp)) xp.le
  simp only [Real.log_div yp.ne' xp.ne',mul_sub,mul_div_cancel₀ y xp.ne',mul_one] at J
  unfold atom; rw [Real.log_div xp.ne' yp.ne']; linarith

theorem atom_pos {x y : ℝ} (xp : 0<x) (yp : 0<y) (diff : x≠y) : 0<atom x y := by
  have N : y/x≠1 := fun h=>diff.symm ((div_eq_one_iff_eq xp.ne').mp h)
  have J:=mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos yp xp) N) xp
  simp only [Real.log_div yp.ne' xp.ne',mul_sub,mul_div_cancel₀ y xp.ne',mul_one] at J
  unfold atom; rw [Real.log_div xp.ne' yp.ne']; linarith

theorem spectral_atoms (p : n→ℝ) (pp : ∀i,0<p i) (U : Matrix n n ℂ)
    (rows : U*U.conjTranspose=1) (cols : U.conjTranspose*U=1) :
    spectralSum p U=∑i,∑j,entry U i j*atom (p j) (p i) := by
  have vac : (∑i,∑j,entry U i j*p i)=∑i,p i := by
    apply Finset.sum_congr rfl; intro i _; rw [←Finset.sum_mul,weighted_row U rows,one_mul]
  have exc : (∑i,∑j,entry U i j*p j)=∑i,p i := by
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _; rw [←Finset.sum_mul,weighted_column U cols,one_mul]
  unfold spectralSum atom
  simp_rw [Real.log_div (pp _).ne' (pp _).ne',mul_add,mul_sub,←mul_assoc,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [vac,exc]; ring

theorem faithful_nonnegative (p : n→ℝ) (pp : ∀i,0<p i) (U : Matrix n n ℂ)
    (rows : U*U.conjTranspose=1) (cols : U.conjTranspose*U=1) : 0≤traceRelative p U := by
  rw [trace_formula p U cols,spectral_atoms p pp U rows cols]
  exact Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>
    mul_nonneg (Complex.normSq_nonneg _) (atom_nonneg (pp j) (pp i))

theorem relative_zero_iff (p : n→ℝ) (pp : ∀i,0<p i) (U : Matrix n n ℂ)
    (rows : U*U.conjTranspose=1) (cols : U.conjTranspose*U=1) :
    traceRelative p U=0 ↔ ∀i j,U i j≠0 → p i=p j := by
  rw [trace_formula p U cols,spectral_atoms p pp U rows cols]
  have pos (i j:n) : 0≤entry U i j*atom (p j) (p i) :=
    mul_nonneg (Complex.normSq_nonneg _) (atom_nonneg (pp j) (pp i))
  constructor
  · intro H i j nz
    have row:=(Finset.sum_eq_zero_iff_of_nonneg (fun i _=>Finset.sum_nonneg fun j _=>pos i j)).mp H i (Finset.mem_univ _)
    have D:=(Finset.sum_eq_zero_iff_of_nonneg (fun j _=>pos i j)).mp row j (Finset.mem_univ _)
    by_contra diff
    exact (mul_pos (Complex.normSq_pos.mpr nz) (atom_pos (pp j) (pp i) (Ne.symm diff))).ne' D
  · intro h; apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
    by_cases N : U i j=0
    · simp [entry,N]
    · rw [h i j N]; simp [atom,(pp j).ne']

#print axioms trace_formula
#print axioms faithful_nonnegative
#print axioms relative_zero_iff
end AdS4CFT3.WeylRelative
