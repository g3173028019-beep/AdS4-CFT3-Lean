import AdS4CFT3.TwistedABJMActualPreconditionedDeterminantComparison
/-! # Remove the factorial loss in true preconditioned determinant bounds

The complex Cartesian sup action controls each row's *entire*
absolute-value sum, using the phase-aligned test vector. In the
Leibniz formula the permutation products are a nonnegative subset
of all row-wise function-choice products, whose sum is exactly the
product of row sums. Thus ||A||∞→∞≤C implies |det A|≤C^n
with no n! loss. Applying also to the true inverse gives
(1−c)^n≤|det A|≤(1+c)^n under the same old near-identity margin.
The logarithmic correction of the actual original microscopic
Jacobian is consequently O(N), without an O(N log N) allowance.
-/
noncomputable section
open scoped Classical Matrix ComplexConjugate NNReal
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Matrix Finset Complex
variable {I:Type*}[Fintype I][DecidableEq I]

def alignedRowPhase(a:ℂ):ℂ:=if a=0 then 0 else conj a/(‖a‖:ℂ)

theorem aligned_row_phase_norm(a:ℂ):‖alignedRowPhase a‖≤1:=by
  by_cases A:a=0
  · simp [alignedRowPhase,A]
  · rw [alignedRowPhase,if_neg A,norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    rw [div_self (norm_ne_zero_iff.mpr A)]

theorem aligned_row_phase_product(a:ℂ):a*alignedRowPhase a=(‖a‖:ℂ):=by
  by_cases A:a=0
  · simp [alignedRowPhase,A]
  · rw [alignedRowPhase,if_neg A,←mul_div_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
    field_simp [show (‖a‖:ℂ)≠0 by exact_mod_cast (norm_ne_zero_iff.mpr A)]
    <;>ring

theorem matrix_sup_action_row_absolute_sum(A:Matrix I I ℂ){C:ℝ}(C0:0≤C)
    (H:∀w:I→ℂ,‖A.mulVec w‖≤C*‖w‖)(i:I):
    (∑j:I,‖A i j‖)≤C:=by
  let w(j:I):ℂ:=alignedRowPhase (A i j)
  have w1:‖w‖≤1:=(pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    (fun j=>aligned_row_phase_norm _)
  have W:A.mulVec w i=((∑j:I,‖A i j‖:ℝ):ℂ):=by
    unfold Matrix.mulVec dotProduct
    rw [Complex.ofReal_sum]
    exact sum_congr rfl fun j _=>aligned_row_phase_product _
  have B:‖A.mulVec w i‖=(∑j:I,‖A i j‖):=by
    rw [W,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun j _=>norm_nonneg _)]
  rw [←B]
  exact ((norm_le_pi_norm (A.mulVec w) i).trans (H w)).trans (by simpa using mul_le_mul_of_nonneg_left w1 C0)

theorem matrix_det_row_absolute_sum_bound(A:Matrix I I ℂ):
    ‖A.det‖≤∏i:I,∑j:I,‖A i j‖:=by
  rw [←Matrix.det_transpose A,Matrix.det_apply]
  apply (norm_sum_le _ _).trans
  let f:Equiv.Perm I→(I→I):=fun p=>p
  have inj:Function.Injective f:=by intro p q e;exact Equiv.ext (fun i=>congrFun e i)
  calc
    _≤∑p:Equiv.Perm I,∏i:I,‖A i (p i)‖:=by
      apply sum_le_sum
      intro p _
      have E:‖Equiv.Perm.sign p • (∏i,Aᵀ (p i) i)‖=‖∏i,Aᵀ (p i) i‖:=by
        rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h|h <;>simp [h,Units.smul_def]
      rw [E,norm_prod]
      rfl
    _=∑q∈(univ:Finset (Equiv.Perm I)).image f,∏i:I,‖A i (q i)‖:=by
      rw [sum_image (fun p _ q _ h=>inj h)]
    _≤∑q:I→I,∏i:I,‖A i (q i)‖:=sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun q _ _=>prod_nonneg fun i _=>norm_nonneg _)
    _=_:=(Fintype.prod_sum (fun i j:I=>‖A i j‖)).symm

theorem matrix_sup_action_det_bound_sharp(A:Matrix I I ℂ){C:ℝ}(C0:0≤C)
    (H:∀w:I→ℂ,‖A.mulVec w‖≤C*‖w‖):
    ‖A.det‖≤C^(Fintype.card I):=by
  calc
    _≤∏i:I,∑j:I,‖A i j‖:=matrix_det_row_absolute_sum_bound A
    _≤∏_:I,C:=prod_le_prod₀ (fun i _=>sum_nonneg fun j _=>norm_nonneg _)
      (fun i _=>matrix_sup_action_row_absolute_sum A C0 H i)
    _=_:=by simp

theorem matrix_near_identity_det_bounds_sharp(A:Matrix I I ℂ){c:ℝ}(c0:0≤c)(c1:c<1)
    (Q:∀w:I→ℂ,‖w-A.mulVec w‖≤c*‖w‖):
    A.det≠0∧(1-c)^(Fintype.card I)≤‖A.det‖∧‖A.det‖≤(1+c)^(Fintype.card I):=by
  obtain ⟨U,L,J⟩:=matrix_sup_action_near_identity_bounds A c0 c1 Q
  have Inv:IsUnit A:=Matrix.mulVec_injective_iff_isUnit.mp J
  have Det:IsUnit A.det:=(Matrix.isUnit_iff_isUnit_det A).mp Inv
  have nz:A.det≠0:=isUnit_iff_ne_zero.mp Det
  have HD:=matrix_sup_action_det_bound_sharp A (show 0≤1+c by linarith) U
  have W(w:I→ℂ):‖A⁻¹.mulVec w‖≤(1-c)⁻¹*‖w‖:=by
    have E:=L (A⁻¹.mulVec w)
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ Det,Matrix.one_mulVec] at E
    rw [←div_eq_inv_mul,le_div_iff₀ (sub_pos.mpr c1)]
    nlinarith
  have HID:=matrix_sup_action_det_bound_sharp A⁻¹ (inv_nonneg.mpr (sub_nonneg.mpr c1.le)) W
  have P:‖A⁻¹.det‖*‖A.det‖=1:=by
    rw [←norm_mul,Matrix.det_nonsing_inv_mul_det A Det,norm_one]
  have E:=mul_le_mul_of_nonneg_right HID (norm_nonneg A.det)
  rw [P,inv_pow,←div_eq_inv_mul,le_div_iff₀ (pow_pos (sub_pos.mpr c1) _),one_mul] at E
  exact ⟨nz,E,HD⟩

theorem matrix_near_identity_log_det_bounds_sharp(A:Matrix I I ℂ){c:ℝ}(c0:0≤c)(c1:c<1)
    (Q:∀w:I→ℂ,‖w-A.mulVec w‖≤c*‖w‖):
    A.det≠0∧(Fintype.card I:ℝ)*Real.log (1-c)≤Real.log ‖A.det‖∧
      Real.log ‖A.det‖≤(Fintype.card I:ℝ)*Real.log (1+c):=by
  obtain ⟨nz,L,U⟩:=matrix_near_identity_det_bounds_sharp A c0 c1 Q
  have D:0<1-c:=sub_pos.mpr c1
  refine ⟨nz,?_,?_⟩
  · simpa only [Real.log_pow] using Real.log_le_log (pow_pos D _) L
  · simpa only [Real.log_pow] using Real.log_le_log (norm_pos_iff.mpr nz) U

variable {N k:ℕ}{τ:ℂ}{Y:Flavors}
theorem actual_preconditioned_original_log_det_comparison_sharp(ny:∀a,Y a≠0)
    (l w:CoeffPoint N)(R:actualLogChartRegular Y l)(W:actualLogChartRegular Y w)
    (B:CoeffPoint N→L[ℂ]CoeffPoint N){c:ℝ≥0}(c1:c<1)
    (Ql:‖ContinuousLinearMap.id ℂ (CoeffPoint N)-B.comp
      (fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l)‖₊≤c)
    (Qw:‖ContinuousLinearMap.id ℂ (CoeffPoint N)-B.comp
      (fderiv ℂ (actualLogMultiplicativeResidual k τ Y) w)‖₊≤c):
    |Real.log ‖(originalJacobian k τ Y (lowerTuple (actualExpCartanLogPoint w))
        (upperTuple (actualExpCartanLogPoint w))).det‖-
      Real.log ‖(originalJacobian k τ Y (lowerTuple (actualExpCartanLogPoint l))
        (upperTuple (actualExpCartanLogPoint l))).det‖|≤
      2*(N:ℝ)*(Real.log (1+(c:ℝ))-Real.log (1-(c:ℝ))):=by
  let P:=actualPreconditionerMatrix B
  let Jl:=originalJacobian k τ Y (lowerTuple (actualExpCartanLogPoint l)) (upperTuple (actualExpCartanLogPoint l))
  let Jw:=originalJacobian k τ Y (lowerTuple (actualExpCartanLogPoint w)) (upperTuple (actualExpCartanLogPoint w))
  have c1r:(c:ℝ)<1:=by exact_mod_cast c1
  obtain ⟨Nl,Ll,Ul⟩:=matrix_near_identity_log_det_bounds_sharp (P*Jl) c.coe_nonneg c1r
    (actual_preconditioned_matrix_near_identity ny l R B Ql)
  obtain ⟨Nw,Lw,Uw⟩:=matrix_near_identity_log_det_bounds_sharp (P*Jw) c.coe_nonneg c1r
    (actual_preconditioned_matrix_near_identity ny w W B Qw)
  rw [Matrix.det_mul] at Nl Nw
  obtain ⟨Np,Njl⟩:=mul_ne_zero_iff.mp Nl
  have Njw:Jw.det≠0:=(mul_ne_zero_iff.mp Nw).2
  have card:Fintype.card (CoeffIndex N)=2*N:=by simp [CoeffIndex];omega
  rw [card,Matrix.det_mul,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr Np) (norm_ne_zero_iff.mpr Njl)] at Ll Ul
  rw [card,Matrix.det_mul,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr Np) (norm_ne_zero_iff.mpr Njw)] at Lw Uw
  push_cast at Ll Ul Lw Uw
  change |Real.log ‖Jw.det‖-Real.log ‖Jl.det‖|≤_
  exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms matrix_near_identity_det_bounds_sharp
#print axioms actual_preconditioned_original_log_det_comparison_sharp
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
