import AdS4CFT3.TwistedABJMActualWeightedCSReferenceInverse
import AdS4CFT3.TwistedABJMActualSharpPreconditionedDeterminant
/-!
# Log determinant lower bound from the local weighted inverse

The local weights enter the determinant only through their exact
finite product, not through the smallest microscopic spacing.
The genuine reference-row weighted inverse bound controls the
inverse of P^{-1} J P^{-1}. The row determinant estimate on that
inverse then gives log|det J| ≥ -2N log L + 4 Σ_i log p_i.
-/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Matrix Finset Complex
variable {N k:ℕ}

def pairedWeightDiagonal(p:Fin N→ℝ):Matrix (CoeffIndex N) (CoeffIndex N) ℂ:=
  diagonal (fun u=>(pairedNodeWeight p u:ℂ))

def pairedScaledJacobian(k:ℕ)(g:Fin N→Fin N→ℂ)(p:Fin N→ℝ):
    Matrix (CoeffIndex N) (CoeffIndex N) ℂ:=
  pairedWeightDiagonal (fun i=>(p i)⁻¹)*edgeJacobian (k:ℂ) g*
    pairedWeightDiagonal (fun i=>(p i)⁻¹)

lemma paired_weight_matrix_mulVec(p:Fin N→ℝ)(w:CoeffPoint N):
    (pairedWeightDiagonal p).mulVec w=pairedWeightedVector p w:=by
  funext u
  simp [pairedWeightDiagonal,pairedWeightedVector,mulVec_diagonal]

lemma paired_weight_inverse_cancel(p:Fin N→ℝ)(P:∀i,0<p i)(w:CoeffPoint N):
    pairedWeightedVector p (pairedWeightedVector (fun i=>(p i)⁻¹) w)=w:=by
  funext u
  cases u <;>simp [pairedWeightedVector,pairedNodeWeight,←mul_assoc,←Complex.ofReal_mul,
    ←Complex.ofReal_inv,(P _).ne']

lemma paired_scaled_action(k:ℕ)(g:Fin N→Fin N→ℂ)(p:Fin N→ℝ)(w:CoeffPoint N):
    (pairedScaledJacobian k g p).mulVec w=
      pairedWeightedVector (fun i=>(p i)⁻¹)
        ((edgeJacobian (k:ℂ) g).mulVec (pairedWeightedVector (fun i=>(p i)⁻¹) w)):=by
  unfold pairedScaledJacobian
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,paired_weight_matrix_mulVec,paired_weight_matrix_mulVec]

lemma paired_weight_det_nonzero(p:Fin N→ℝ)(P:∀i,0<p i):
    (pairedWeightDiagonal (fun i=>(p i)⁻¹)).det≠0:=by
  rw [pairedWeightDiagonal,det_diagonal]
  apply prod_ne_zero_iff.mpr
  intro u _
  cases u <;>simp [pairedNodeWeight,(P _).ne']

lemma paired_scaled_J_nonzero(hk:0<k)(g:Fin N→Fin N→ℂ)(p:Fin N→ℝ)
    (P:∀i,0<p i)(c:ℝ)(c0:0<c)(D:∀i j,c*p i*p j≤ -(g i j).im):
    (pairedScaledJacobian k g p).det≠0:=by
  have J:(edgeJacobian (k:ℂ) g).det≠0:=by
    intro E
    obtain ⟨w,W,K⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr E
    exact W (actual_strict_edge_action_kernel hk g w
      (fun i j=>(mul_pos (mul_pos c0 (P i)) (P j)).trans_le (D i j)) K)
  unfold pairedScaledJacobian
  rw [det_mul,det_mul]
  exact mul_ne_zero (mul_ne_zero (paired_weight_det_nonzero p P) J) (paired_weight_det_nonzero p P)

theorem actual_paired_scaled_inverse_norm(hk:0<k)(i0:Fin N)
    (g:Fin N→Fin N→ℂ)(p:Fin N→ℝ)(p0:∀i,0<p i)(p1:∀i,p i≤1)
    (c:ℝ)(c0:0<c)(D:∀i j,c*p i*p j≤ -(g i j).im)
    (M:ℝ)(M0:0≤M)(Adm:∑j:Fin N,‖g i0 j‖^2/(-(g i0 j).im)≤M)
    (v:CoeffPoint N):
    ‖(pairedScaledJacobian k g p)⁻¹.mulVec v‖≤
      (1+8/(k:ℝ)^2+2*(N:ℝ)*(8*M/(k:ℝ)^2+6/(c*(p i0)^2)))*‖v‖:=by
  let A:=pairedScaledJacobian k g p
  let z:=A⁻¹.mulVec v
  have Inv:IsUnit A.det:=isUnit_iff_ne_zero.mpr (paired_scaled_J_nonzero hk g p p0 c c0 D)
  have H:=actual_reference_weighted_inverse_bound hk i0 g p p0 p1 c c0 D M M0 Adm
    (pairedWeightedVector (fun i=>(p i)⁻¹) z)
  rw [paired_weight_inverse_cancel p p0,←paired_scaled_action] at H
  change _≤_*‖A.mulVec z‖ at H
  dsimp only [z] at H
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ Inv,Matrix.one_mulVec] at H
  exact H

theorem paired_weight_inverse_logdet(p:Fin N→ℝ)(p0:∀i,0<p i):
    Real.log ‖(pairedWeightDiagonal (fun i=>(p i)⁻¹)).det‖=
      -2*(∑i:Fin N,Real.log (p i)):=by
  rw [pairedWeightDiagonal,det_diagonal,norm_prod,
    Real.log_prod (fun u _=>
      norm_ne_zero_iff.mpr (by cases u <;>simp [pairedNodeWeight,(p0 _).ne'])),
    Fintype.sum_sum_type]
  simp only [pairedNodeWeight,Sum.elim_inl,Sum.elim_inr,Complex.norm_real,Real.norm_eq_abs]
  simp_rw [abs_of_pos (inv_pos.mpr (p0 _)),Real.log_inv,Finset.sum_neg_distrib]
  ring

theorem actual_paired_logdet_reference_lower(hk:0<k)(i0:Fin N)
    (g:Fin N→Fin N→ℂ)(p:Fin N→ℝ)(p0:∀i,0<p i)(p1:∀i,p i≤1)
    (c:ℝ)(c0:0<c)(D:∀i j,c*p i*p j≤ -(g i j).im)
    (M:ℝ)(M0:0≤M)(Adm:∑j:Fin N,‖g i0 j‖^2/(-(g i0 j).im)≤M):
    4*(∑i:Fin N,Real.log (p i))-2*(N:ℝ)*
      Real.log (1+8/(k:ℝ)^2+2*(N:ℝ)*(8*M/(k:ℝ)^2+6/(c*(p i0)^2)))≤
      Real.log ‖(edgeJacobian (k:ℂ) g).det‖:=by
  let A:=pairedScaledJacobian k g p
  let L:=1+8/(k:ℝ)^2+2*(N:ℝ)*(8*M/(k:ℝ)^2+6/(c*(p i0)^2))
  have L0:0<L:=by positivity
  have AN:A.det≠0:=paired_scaled_J_nonzero hk g p p0 c c0 D
  have AU:IsUnit A.det:=isUnit_iff_ne_zero.mpr AN
  have P:=matrix_sup_action_det_bound_sharp A⁻¹ L0.le
    (actual_paired_scaled_inverse_norm hk i0 g p p0 p1 c c0 D M M0 Adm)
  have I0:‖A⁻¹.det‖*‖A.det‖=1:=by
    rw [←norm_mul,Matrix.det_nonsing_inv_mul_det _ AU,norm_one]
  have I1:0<‖A⁻¹.det‖:=by
    by_contra H
    have E:‖A⁻¹.det‖=0:=le_antisymm (le_of_not_gt H) (norm_nonneg _)
    rw [E,zero_mul] at I0
    norm_num at I0
  have R:=Real.log_le_log I1 P
  have Z:=congrArg Real.log I0
  rw [Real.log_mul I1.ne' (norm_ne_zero_iff.mpr AN),Real.log_one] at Z
  have F:(Fintype.card (CoeffIndex N):ℝ)=2*(N:ℝ):=by simp [CoeffIndex];ring
  rw [Real.log_pow,F] at R
  have Lower: -2*(N:ℝ)*Real.log L≤Real.log ‖A.det‖:=by linarith
  have WN:(pairedWeightDiagonal (fun i=>(p i)⁻¹)).det≠0:=paired_weight_det_nonzero p p0
  have JN:(edgeJacobian (k:ℂ) g).det≠0:=by
    intro E
    apply AN
    simp [A,pairedScaledJacobian,det_mul,E]
  dsimp [A,pairedScaledJacobian] at Lower
  rw [det_mul,det_mul,norm_mul,norm_mul,
    Real.log_mul (mul_ne_zero (norm_ne_zero_iff.mpr WN) (norm_ne_zero_iff.mpr JN)) (norm_ne_zero_iff.mpr WN),
    Real.log_mul (norm_ne_zero_iff.mpr WN) (norm_ne_zero_iff.mpr JN),
    paired_weight_inverse_logdet p p0] at Lower
  change 4*(∑i:Fin N,Real.log (p i))-2*(N:ℝ)*Real.log L≤_
  linarith

end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
