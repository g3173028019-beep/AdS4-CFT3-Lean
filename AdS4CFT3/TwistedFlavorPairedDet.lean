import AdS4CFT3.TwistedFlavorPairedHessian
import Mathlib.LinearAlgebra.Matrix.PosDef
/-! Exact finite-rank factorization of the absolute handle determinant in
conjugate coordinates. The angular wall factor must be retained. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Complex Finset Matrix Chamber Chamber.Homotopy Independent Baryonic
open scoped Matrix

theorem paired_det {N:ℕ}(k:ℝ)(G:Fin N→Fin N→ℂ)
    (h:∀i j,star (G i j)= -G j i):
    (jMatrix (k:ℂ) G).det = ((pairedJacReal k G).det:ℂ) := by
  have hi:=congrArg Matrix.det (pair_basis_inverse N)
  rw [Matrix.det_mul,Matrix.det_one] at hi
  have he:=congrArg Matrix.det (paired_matrix_transform k G h)
  rw [Matrix.det_mul,Matrix.det_mul,←RingHom.map_det] at he
  have e:(pairBasisInv N).det*(jMatrix (k:ℂ) G).det*(pairBasis N).det =
      (jMatrix (k:ℂ) G).det := by
    rw [mul_right_comm,hi,one_mul]
  rw [e] at he
  exact he

def pairedSymHessian {N:ℕ}(k:ℝ)(G:Fin N→Fin N→ℂ):Matrix (Cartan N) (Cartan N) ℝ :=
  Matrix.fromBlocks (radialBlock G) (mixedBlock k G) (mixedBlock k G).transpose (-angularBlock G)

theorem paired_absolute_det {N:ℕ}(k:ℝ)(G:Fin N→Fin N→ℂ)
    (h:∀i j,star (G i j)= -G j i):
    ‖(jMatrix (k:ℂ) G).det‖ = |(pairedSymHessian k G).det| := by
  rw [paired_det k G h,Complex.norm_real]
  have e:pairedSymHessian k G =
      (pairedJacReal k G).submatrix (Equiv.sumComm _ _) (Equiv.refl _) := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [e,Matrix.abs_det_submatrix_equiv_equiv]
  rfl

def radialSchur {N:ℕ}(k:ℝ)(G:Fin N→Fin N→ℂ):Matrix (Fin N) (Fin N) ℝ :=
  radialBlock G + mixedBlock k G * (angularBlock G)⁻¹ * (mixedBlock k G).transpose

theorem paired_schur_det {N:ℕ}(k:ℝ)(G:Fin N→Fin N→ℂ)
    (h:∀i j,star (G i j)= -G j i)
    (ha:(angularBlock G).det ≠ 0):
    ‖(jMatrix (k:ℂ) G).det‖ = |(angularBlock G).det| * |(radialSchur k G).det| := by
  have hn : IsUnit (-angularBlock G).det := by
    rw [Matrix.det_neg]
    exact (isUnit_iff_ne_zero.mpr (by positivity : (-1:ℝ)^Fintype.card (Fin N) ≠ 0)).mul (isUnit_iff_ne_zero.mpr ha)
  have hinv : (-angularBlock G)⁻¹ = -(angularBlock G)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.neg_mul,Matrix.mul_neg,neg_neg,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha)]
  letI := Matrix.invertibleOfIsUnitDet (-angularBlock G) hn
  rw [paired_absolute_det k G h]
  unfold pairedSymHessian radialSchur
  rw [Matrix.det_fromBlocks₂₂,Matrix.invOf_eq_nonsing_inv,hinv,Matrix.mul_neg,Matrix.neg_mul,sub_neg_eq_add,
    abs_mul,Matrix.det_neg,abs_mul,abs_pow]
  simp

#print axioms paired_det
#print axioms paired_schur_det
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
