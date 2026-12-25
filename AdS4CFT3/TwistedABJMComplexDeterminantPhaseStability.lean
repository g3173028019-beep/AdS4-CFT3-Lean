import AdS4CFT3.TwistedABJMPreconditionedDeterminantNormBound
import AdS4CFT3.TwistedABJMActualRowRelativePerturbation
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.Complex.Polynomial.Basic
/-! # Relative complex determinant perturbation through actual eigenvalues

If a complex matrix P acts within δ of identity in the sup operator
norm, every characteristic root μ satisfies |μ−1|≤δ (using a
nonzero exact eigenvector, not normality). The determinant is the
product of these roots WITH multiplicity, so its complex error is
  |det P−1|≤(1+δ)^n−1.
This retains phase, unlike determinant log-modulus estimates, and
does not pay a factorial factor. It can certify quantitative phase
transfer when the two preconditioned true original Jacobians are
sufficiently close to each other, with nδ→0.
-/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Matrix Polynomial Complex
variable {I:Type*}[Fintype I][DecidableEq I]

theorem complex_multiset_product_near_one (s:Multiset ℂ){δ:ℝ}(δ0:0≤δ)
    (Q:∀x∈s,‖x-1‖≤δ):
    ‖s.prod-1‖≤(1+δ)^s.card-1:=by
  induction s using Multiset.induction_on with
  | empty=>simp
  | cons x s ih=>
    have X:=Q x (Multiset.mem_cons_self _ _)
    have Y:=ih (fun y hy=>Q y (Multiset.mem_cons_of_mem hy))
    have b0:0≤(1+δ)^s.card-1:=sub_nonneg.mpr (one_le_pow₀ (by linarith))
    rw [Multiset.prod_cons,Multiset.card_cons,pow_succ]
    exact (relative_product_deviation δ0 b0 X Y).trans_eq (by ring)

theorem matrix_characteristic_root_near_identity (A:Matrix I I ℂ){δ:ℝ}
    (Q:∀w:I→ℂ,‖w-A.mulVec w‖≤δ*‖w‖)
    {μ:ℂ}(R:μ∈A.charpoly.roots):
    ‖μ-1‖≤δ:=by
  have root: A.charpoly.eval μ=0:=
    (Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero).mp R
  let C:=Matrix.scalar I μ-A
  have det:C.det=0:=by rw [←Matrix.eval_charpoly];exact root
  have NI:¬Function.Injective C.mulVec:=by
    intro inj
    have U:=Matrix.mulVec_injective_iff_isUnit.mp inj
    have D: C.det≠0:=isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det C).mp U)
    exact D det
  rw [Function.Injective] at NI
  push_neg at NI
  obtain ⟨x,y,E,ne⟩:=NI
  let w:=x-y
  have nw:w≠0:=sub_ne_zero.mpr ne
  have CW:C.mulVec w=0:=by rw [show w=x-y from rfl,Matrix.mulVec_sub,E,sub_self]
  have F:Matrix.scalar I μ=μ•(1:Matrix I I ℂ):=by ext i j; by_cases e:i=j <;> simp [Matrix.scalar_apply,Matrix.one_apply,e]
  change (Matrix.scalar I μ-A).mulVec w=0 at CW
  rw [F,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec] at CW
  have W:A.mulVec w=μ•w:=(sub_eq_zero.mp CW).symm
  have B:=Q w
  rw [W,show w-μ•w=(1-μ)•w by rw [sub_smul,one_smul],norm_smul,norm_sub_rev] at B
  exact le_of_mul_le_mul_right B (norm_pos_iff.mpr nw)

theorem matrix_complex_determinant_near_identity(A:Matrix I I ℂ){δ:ℝ}(δ0:0≤δ)
    (Q:∀w:I→ℂ,‖w-A.mulVec w‖≤δ*‖w‖):
    ‖A.det-1‖≤(1+δ)^(Fintype.card I)-1:=by
  have R:∀μ∈A.charpoly.roots,‖μ-1‖≤δ:=fun μ h=>matrix_characteristic_root_near_identity A Q h
  have H:=complex_multiset_product_near_one A.charpoly.roots δ0 R
  rw [←Matrix.det_eq_prod_roots_charpoly,
    ←(IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots,Matrix.charpoly_natDegree_eq_dim] at H
  exact H

#print axioms matrix_complex_determinant_near_identity
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
