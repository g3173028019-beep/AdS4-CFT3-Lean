import AdS4CFT3.D4VacuumCurvedNotStraight
import AdS4CFT3.D4VacuumBiunitaryHessian
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! # Nonlinear stack-sector decoupling and persistence of the sextic obstruction

Turning off the cross-stack matrix entries is an off-shell sector in which
the actual ABJM potential, not merely its Hessian, exactly splits. A
spectator brane vacuum of arbitrary finite rank cannot cancel or renormalize
the sextic obstruction on the two-color occupied-stack test above. This
does not claim dynamical decoupling when the bifundamental sources are on. -/
noncomputable section
namespace AdS4CFT3.D4VacuumNonlinearStackEmbedding
open Matrix
open ABJM (ColorMatrix threeBracket bracketTrace twiceUpsilon hilbertSchmidtSq normalizedPotential)
open D4VacuumMatterVariation (Field)
def blockMat {r s:ℕ} (M:ColorMatrix r×ColorMatrix s):ColorMatrix (r+s) :=
  reindexStarAlgEquiv ℂ ℂ finSumFinEquiv (fromBlocks M.1 0 0 M.2)
theorem add {r s:ℕ} (A B:ColorMatrix r×ColorMatrix s):blockMat (A+B)=blockMat A+blockMat B := by
  simp only [blockMat,Prod.fst_add,Prod.snd_add,←map_add,Matrix.fromBlocks_add,add_zero]
theorem scal {r s:ℕ} (c:ℂ) (A:ColorMatrix r×ColorMatrix s):blockMat (c • A)=c • blockMat A := by
  simp only [blockMat,Prod.smul_fst,Prod.smul_snd,←map_smul,Matrix.fromBlocks_smul,smul_zero]
def embedding (r s:ℕ):(ColorMatrix r×ColorMatrix s)→ₗ[ℂ]ColorMatrix (r+s) where
  toFun:=blockMat
  map_add':=add
  map_smul':=scal
theorem mul {r s:ℕ} (A B:ColorMatrix r×ColorMatrix s) : embedding r s (A*B)=embedding r s A*embedding r s B := by
  change blockMat (A*B)=blockMat A*blockMat B
  simp only [blockMat,Prod.fst_mul,Prod.snd_mul,←map_mul,Matrix.fromBlocks_multiply,
    Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add]
theorem adj {r s:ℕ} (A:ColorMatrix r×ColorMatrix s) : embedding r s (star A)=star (embedding r s A) := by
  change blockMat (star A)=star (blockMat A)
  simp only [blockMat,Prod.fst_star,Prod.snd_star,←map_star,Matrix.star_eq_conjTranspose,
    Matrix.fromBlocks_conjTranspose,Matrix.conjTranspose_zero]
theorem bracket {r s:ℕ} (A B C:ColorMatrix r×ColorMatrix s) :
    threeBracket (embedding r s A) (embedding r s B) (embedding r s C)=embedding r s (threeBracket A B C) := by
  simp only [threeBracket,←adj,←mul,←map_sub]
def together {r s:ℕ} (Y:Field r) (Z:Field s):Field (r+s):=fun a=>embedding r s (Y a,Z a)
theorem traces {r s:ℕ} (Y:Field r) (Z:Field s) (d:Fin 4):
    bracketTrace (together Y Z) d=embedding r s (bracketTrace Y d,bracketTrace Z d) := by
  simp only [bracketTrace,together,bracket,←map_sum]
  congr 1
theorem upsilon {r s:ℕ} (Y:Field r) (Z:Field s) (a b c:Fin 4):
    twiceUpsilon (together Y Z) a b c=embedding r s (twiceUpsilon Y a b c,twiceUpsilon Z a b c) := by
  simp only [twiceUpsilon,traces,together,bracket]
  split_ifs <;> simp only [←map_zero (embedding r s),←map_add,←map_sub,←map_nsmul] <;> rfl
theorem tr {r s:ℕ} (A:ColorMatrix r×ColorMatrix s): (embedding r s A).trace=A.1.trace+A.2.trace := by
  rw [←Matrix.trace_fromBlocks A.1 (0:Matrix (Fin r) (Fin s) ℂ) (0:Matrix (Fin s) (Fin r) ℂ) A.2]
  apply Fintype.sum_equiv finSumFinEquiv.symm;intro i; rfl
theorem norm {r s:ℕ} (A:ColorMatrix r×ColorMatrix s):
    hilbertSchmidtSq (embedding r s A)=hilbertSchmidtSq A.1+hilbertSchmidtSq A.2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,D4VacuumBiunitaryHessian.hs_trace,D4VacuumBiunitaryHessian.hs_trace,
    D4VacuumBiunitaryHessian.hs_trace,←adj,←mul,tr];rfl
theorem full_action {r s:ℕ} (Y:Field r) (Z:Field s):
    normalizedPotential (together Y Z)=normalizedPotential Y+normalizedPotential Z := by
  simp only [normalizedPotential,upsilon,norm,Finset.sum_add_distrib]
theorem spectator {s:ℕ} {W:Field s} (h:normalizedPotential W=0) (t:ℝ) :
    normalizedPotential (together (D4VacuumEnhancedCommutators.axis 2+t • D4VacuumCurvedNotStraight.Z) W)=
      t^6*normalizedPotential D4VacuumCurvedNotStraight.Z := by
  rw [full_action,h,add_zero,D4VacuumCurvedNotStraight.exact_straight]
theorem obstruction_persists {s:ℕ} {W:Field s} (h:normalizedPotential W=0) {t:ℝ} (ne:t≠0) :
    0<normalizedPotential (together (D4VacuumEnhancedCommutators.axis 2+t • D4VacuumCurvedNotStraight.Z) W) := by
  rw [spectator h];exact mul_pos (by positivity) D4VacuumCurvedNotStraight.sixth_positive

end AdS4CFT3.D4VacuumNonlinearStackEmbedding
#print axioms AdS4CFT3.D4VacuumNonlinearStackEmbedding.full_action
#print axioms AdS4CFT3.D4VacuumNonlinearStackEmbedding.obstruction_persists
