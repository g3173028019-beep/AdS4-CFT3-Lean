import AdS4CFT3.TwistedABJMActualPairedJacobianDissipation
import AdS4CFT3.TwistedABJMActualSplitPairedJacobian
import Mathlib.Algebra.Order.Star.Real
/-!
# Exact positive paired natural-strip physical determinant factorization

The signed CS block determinant is det H times the determinant of
L + K^T H^{-1} K.  Both factors are strictly positive on the
original natural strip: H has the true diagonal dissipation, the
Schur block is semidefinite and its determinant is nonzero by the
already established true CS kernel theorem. This exposes the
near-wall multiplier without assuming that its two factors can be
estimated independently by a uniform gap.
-/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Matrix Finset Complex
variable {N k:ℕ}

def pairedCSRotation (N:ℕ):Matrix (PairNode N) (PairNode N) ℝ:=
  Matrix.fromBlocks 0 1 (-1) 0

lemma paired_CS_rotation_det (N:ℕ):(pairedCSRotation N).det=1:=by
  let U:Matrix (PairNode N) (PairNode N) ℝ:=fromBlocks 1 1 0 1
  let V:Matrix (PairNode N) (PairNode N) ℝ:=fromBlocks 1 0 (-1) 1
  have E:pairedCSRotation N=U*V*U:=by
    simp [pairedCSRotation,U,V,fromBlocks_multiply]
  have A:U.det=1:=by
    dsimp [U]
    simp [det_fromBlocks_zero₂₁]
  have B:V.det=1:=by
    dsimp [V]
    simp [det_fromBlocks_zero₁₂]
  rw [E,det_mul,det_mul,A,B]
  norm_num

def pairedCSSchur(k:ℝ)(g:Fin N→Fin N→ℂ):RealPairMatrix N:=
  pairedCSL g+(pairedCSK k g)ᵀ*(pairedCSH g)⁻¹*pairedCSK k g

theorem actual_paired_CS_Schur_det (k:ℝ)(g:Fin N→Fin N→ℂ)
    (H:(pairedCSH g).det≠0):
    (pairedCSRealBlock k g).det=(pairedCSH g).det*(pairedCSSchur k g).det:=by
  have B:pairedCSRealBlock k g*pairedCSRotation N=
      fromBlocks (pairedCSH g) (pairedCSK k g) (-(pairedCSK k g)ᵀ) (pairedCSL g):=by
    simp [pairedCSRealBlock,pairedCSRotation,fromBlocks_multiply]
  have E:=congrArg Matrix.det B
  rw [det_mul,paired_CS_rotation_det,mul_one] at E
  rw [E]
  let _:Invertible (pairedCSH g):=Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr H)
  rw [det_fromBlocks₁₁,invOf_eq_nonsing_inv,Matrix.neg_mul,Matrix.neg_mul,sub_neg_eq_add]
  rfl

theorem paired_Schur_posSemidef(k:ℝ)(g:Fin N→Fin N→ℂ)(P:∀i j,g j i= -star (g i j))
    (D:∀i j,0<pairedEdgeD g i j):(pairedCSSchur k g).PosSemidef:=by
  have H:((pairedCSH g)⁻¹).PosDef:=(paired_H_posDef g P D).inv
  have K:=H.posSemidef.conjTranspose_mul_mul_same (pairedCSK k g)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at K
  exact (paired_L_posSemidef g P D).add K

theorem actual_paired_CS_Schur_positive(k:ℕ)(hk:0<k)(g:Fin N→Fin N→ℂ)
    (P:∀i j,g j i= -star (g i j))(D:∀i j,0<pairedEdgeD g i j):
    0<(pairedCSH g).det ∧ 0<(pairedCSSchur (k:ℝ) g).det:=by
  have H:0<(pairedCSH g).det:=(paired_H_posDef g P D).det_pos
  refine ⟨H,?_⟩
  have J:(edgeJacobian (k:ℂ) g).det≠0:=by
    intro Z
    obtain ⟨v,V,K⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr Z
    exact V (actual_strict_edge_action_kernel hk g v D K)
  have S:(pairedCSSchur (k:ℝ) g).det≠0:=by
    intro Z
    apply J
    rw [show (k:ℂ)=((k:ℝ):ℂ) by norm_cast,actual_paired_CS_det_real_block _ g P,
      actual_paired_CS_Schur_det _ g H.ne',Z,mul_zero,Complex.ofReal_zero]
  exact (((paired_Schur_posSemidef (k:ℝ) g P D).posDef_iff_det_ne_zero).mpr S).det_pos

theorem actual_split_paired_logdet_positive_factors (hk:0<k)(θ:Fin 4→ℝ)
    (P:∀a,0<θ a∧θ a<Real.pi)(Bal:∑a:Fin 4,θ a=2*Real.pi)
    (x δ:ActualPairedRealPoint N)
    (OK:δ∈actualSplitPairedAllowed N (actualSplitLowerAngle θ) (actualSplitUpperAngle θ)):
    let g:=actualSplitPairedSlope (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) x δ
    let w:=actualSplitPairedCartan k (actualSplitAngleCenter θ) x δ
    let z:=actualExpCartanLogPoint w
    let J:=originalLogJacobian (k:ℂ) (actualPhysicalAngleFugacity θ) (lowerTuple z) (upperTuple z)
    0<(pairedCSH g).det ∧ 0<(pairedCSSchur (k:ℝ) g).det ∧
      J.det=(((pairedCSH g).det*(pairedCSSchur (k:ℝ) g).det:ℝ):ℂ):=by
  dsimp only
  let g:=actualSplitPairedSlope (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) x δ
  have D:∀i j,0<pairedEdgeD g i j:=actual_split_paired_slope_dissipates _ _
    (actual_split_centered_parameters θ P Bal).1 x δ OK
  have A:=actual_paired_CS_Schur_positive k hk g (actual_split_paired_slope_anti _ _ x δ) D
  refine ⟨A.1,A.2,?_⟩
  rw [actual_split_paired_original_log_det_blocks k θ P Bal x δ OK,
    actual_paired_CS_Schur_det _ _ A.1.ne']

end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
#print axioms AdS4CFT3.Twisted.CyclicSector.GeneralEscape.actual_split_paired_logdet_positive_factors
