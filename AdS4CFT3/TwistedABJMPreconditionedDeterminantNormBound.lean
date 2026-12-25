import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
/-! # Determinant bounds for a uniformly preconditioned true Jacobian

A finite complex matrix A satisfying ||v−Av||∞≤c||v||∞, 0≤c<1,
is invertible. Its entries are bounded by 1+c and inverse entries by
(1−c)⁻¹, using the actual sup-norm action bounds. The elementary
Leibniz determinant estimate then gives
 (1−c)^n/n! ≤ |det A| ≤ n! (1+c)^n.
These bounds suffice for subleading O(n log n) log determinant
control even though they are weaker than the sharp eigenvalue bounds.
They will be applied to the same preconditioner times the original
off-shell microscopic Jacobian at center and exact root.
-/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Matrix Finset
variable {I:Type*}[Fintype I][DecidableEq I]

theorem matrix_sup_action_near_identity_bounds(A:Matrix I I ℂ){c:ℝ}(c0:0≤c)(c1:c<1)
    (Q:∀w:I→ℂ,‖w-A.mulVec w‖≤c*‖w‖):
    (∀w,‖A.mulVec w‖≤(1+c)*‖w‖)∧
    (∀w,(1-c)*‖w‖≤‖A.mulVec w‖)∧Function.Injective A.mulVec:=by
  have U(w:I→ℂ):‖A.mulVec w‖≤(1+c)*‖w‖:=by
    calc
      _≤‖w‖+‖w-A.mulVec w‖:=by simpa only [sub_sub_cancel] using norm_sub_le w (w-A.mulVec w)
      _≤‖w‖+c*‖w‖:=add_le_add_right (Q w) _
      _=_:=by ring
  have L(w:I→ℂ):(1-c)*‖w‖≤‖A.mulVec w‖:=by
    have H:‖w‖≤‖w-A.mulVec w‖+‖A.mulVec w‖:=by
      simpa only [sub_add_cancel] using norm_add_le (w-A.mulVec w) (A.mulVec w)
    linarith [Q w]
  refine ⟨U,L,?_⟩
  intro x y E
  have H:=L (x-y)
  rw [Matrix.mulVec_sub,E,sub_self,norm_zero] at H
  have P:‖x-y‖=0:=by
    by_contra nz
    have N:0<‖x-y‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm nz)
    exact (not_lt_of_ge H) (mul_pos (sub_pos.mpr c1) N)
  exact sub_eq_zero.mp (norm_eq_zero.mp P)

theorem matrix_sup_action_entry_bound(A:Matrix I I ℂ){M:ℝ}(M0:0≤M)
    (Q:∀w:I→ℂ,‖A.mulVec w‖≤M*‖w‖):∀i j,‖A i j‖≤M:=by
  intro i j
  let w:I→ℂ:=Pi.single j 1
  have W:‖w‖≤1:=by
    apply (pi_norm_le_iff_of_nonneg (show 0≤(1:ℝ) by norm_num)).mpr
    intro q
    by_cases E:q=j <;> simp [w,E]
  have B:‖A i j‖≤‖A.mulVec w‖:=by
    have P:=norm_le_pi_norm (A.mulVec w) i
    simpa [w,Matrix.mulVec_single_one] using P
  exact (B.trans (Q w)).trans (by simpa using mul_le_mul_of_nonneg_left W M0)

theorem matrix_sup_action_near_identity_det_bounds(A:Matrix I I ℂ){c:ℝ}(c0:0≤c)(c1:c<1)
    (Q:∀w:I→ℂ,‖w-A.mulVec w‖≤c*‖w‖):
    A.det≠0 ∧ (1-c)^(Fintype.card I)/(Nat.factorial (Fintype.card I):ℝ)≤‖A.det‖ ∧
      ‖A.det‖≤(Nat.factorial (Fintype.card I):ℝ)*(1+c)^(Fintype.card I):=by
  obtain ⟨U,L,J⟩:=matrix_sup_action_near_identity_bounds A c0 c1 Q
  have Inv:IsUnit A:=Matrix.mulVec_injective_iff_isUnit.mp J
  have Det:IsUnit A.det:=(Matrix.isUnit_iff_isUnit_det A).mp Inv
  have nz:A.det≠0:=isUnit_iff_ne_zero.mp Det
  have H:=matrix_sup_action_entry_bound A (show 0≤1+c by linarith) U
  have HD:‖A.det‖≤(Nat.factorial (Fintype.card I):ℝ)*(1+c)^(Fintype.card I):=by
    simpa only [NormedField.toAbsoluteValue_apply,nsmul_eq_mul] using
      (Matrix.det_le (abv:=NormedField.toAbsoluteValue ℂ) H)
  have W(w:I→ℂ):‖A⁻¹.mulVec w‖≤(1-c)⁻¹*‖w‖:=by
    have E:=L (A⁻¹.mulVec w)
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ Det,Matrix.one_mulVec] at E
    rw [←div_eq_inv_mul,le_div_iff₀ (sub_pos.mpr c1)]
    nlinarith
  have HI:=matrix_sup_action_entry_bound A⁻¹ (inv_nonneg.mpr (sub_nonneg.mpr c1.le)) W
  have HID:‖A⁻¹.det‖≤(Nat.factorial (Fintype.card I):ℝ)*((1-c)⁻¹)^(Fintype.card I):=by
    simpa only [NormedField.toAbsoluteValue_apply,nsmul_eq_mul] using
      (Matrix.det_le (abv:=NormedField.toAbsoluteValue ℂ) HI)
  have P:‖A⁻¹.det‖*‖A.det‖=1:=by
    rw [←norm_mul,Matrix.det_nonsing_inv_mul_det A Det,norm_one]
  let n:=Fintype.card I
  have F:0<(Nat.factorial n:ℝ):=by exact_mod_cast Nat.factorial_pos n
  have T:0<(1-c)^n:=pow_pos (sub_pos.mpr c1) _
  refine ⟨nz,?_,HD⟩
  change (1-c)^n/(Nat.factorial n:ℝ)≤‖A.det‖
  have E:=mul_le_mul_of_nonneg_right HID (norm_nonneg A.det)
  rw [P,inv_pow,←div_eq_mul_inv] at E
  change 1≤((Nat.factorial n:ℝ)/(1-c)^n)*‖A.det‖ at E
  rw [div_mul_eq_mul_div,le_div_iff₀ T,one_mul] at E
  rw [div_le_iff₀ F]
  simpa only [mul_comm] using E

#print axioms matrix_sup_action_near_identity_det_bounds
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
