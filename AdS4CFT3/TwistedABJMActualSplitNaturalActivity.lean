import AdS4CFT3.TwistedABJMActualNaturalAggregateInjectivity
import AdS4CFT3.TwistedABJMActualPrincipalVacuumActivity
/-! # True regularity and nonzero physical handle on the enlarged split strip

The normalized sinh aggregate has no original matter-letter pole/zero
and its genuine original tangentEdge has strictly negative imaginary part.
The exact bipartite signed-work kernel argument then proves nonzero
original log determinant for every nonzero CS level, so any original
Weyl-distinct solution in this natural strip is an active physical vacuum.
No individual-letter strict orientation requirement is imposed.
-/
noncomputable section
open scoped Classical Topology NNReal Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Metric Set Matrix
variable {N k:ℕ}

theorem actual_split_strip_original_regular(θ:Fin 4→ℝ)(P:∀a,0<θ a∧θ a<Real.pi)
    (Bal:∑a:Fin 4,θ a=2*Real.pi)(w:CoeffPoint N)(H:actualSplitCartanStrip θ w):
    actualLogChartRegular (actualPhysicalAngleFugacity θ) w:=by
  refine ⟨fun _=>Complex.exp_ne_zero _,fun _=>Complex.exp_ne_zero _,?_⟩
  intro i j
  change regular (actualPhysicalAngleFugacity θ) (Complex.exp (w (.inr j))/Complex.exp (w (.inl i)))
  rw [←Complex.exp_sub]
  have E:w (.inr j)-w (.inl i)=actualSplitShiftedPair θ w i j+I*(actualSplitAngleCenter θ:ℂ):=by
    unfold actualSplitShiftedPair
    ring
  rw [E]
  exact actual_split_physical_matter_regular θ P Bal _ (H i j)

attribute [local irreducible] tangentEdge in
theorem actual_split_strip_original_log_det_nonzero(hk:0<k)(θ:Fin 4→ℝ)(P:∀a,0<θ a∧θ a<Real.pi)
    (Bal:∑a:Fin 4,θ a=2*Real.pi)(w:CoeffPoint N)(H:actualSplitCartanStrip θ w):
    (originalLogJacobian (k:ℂ) (actualPhysicalAngleFugacity θ)
      (lowerTuple (actualExpCartanLogPoint w)) (upperTuple (actualExpCartanLogPoint w))).det≠0:=by
  let g(i j:Fin N):ℂ:=tangentEdge (actualPhysicalAngleFugacity θ)
    (Complex.exp (w (.inr j))/Complex.exp (w (.inl i)))
  change (edgeJacobian (k:ℂ) g).det≠0
  intro E
  obtain ⟨v,nz,K⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr E
  have D(i j:Fin N):0< -(g i j).im:=by
    dsimp [g]
    rw [←Complex.exp_sub,show w (.inr j)-w (.inl i)=actualSplitShiftedPair θ w i j+I*(actualSplitAngleCenter θ:ℂ) by
      unfold actualSplitShiftedPair;ring,←actual_split_physical_tangent_edge θ P Bal _ (H i j)]
    exact actual_split_natural_slope_strict_dissipation _ _ (actual_split_centered_parameters θ P Bal).1 _ (H i j)
  exact nz (actual_strict_edge_action_kernel hk g v D K)

theorem actual_split_strict_vacuum_active(hk:0<k)(η:ℂ)(θ:Fin 4→ℝ)(P:∀a,0<θ a∧θ a<Real.pi)
    (Bal:∑a:Fin 4,θ a=2*Real.pi)(w:CoeffPoint N)
    (H:actualSplitCartanStrip θ w)(W:actualLogChartDistinct w)
    (V:solutions k (Complex.exp η) (actualPhysicalAngleFugacity θ)
      (lowerTuple (actualExpCartanLogPoint w)) (upperTuple (actualExpCartanLogPoint w))):
    ActiveOriginalVacuum k (Complex.exp η) (actualPhysicalAngleFugacity θ) (actualExpCartanLogPoint w):=by
  let z:=actualExpCartanLogPoint w
  let Y:=actualPhysicalAngleFugacity θ
  have Reg:=actual_split_strip_original_regular θ P Bal w H
  have Det:(originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z)).det≠0:=
    actual_split_strip_original_log_det_nonzero hk θ P Bal w H
  have DJ:(originalJacobian k (Complex.exp η) Y (lowerTuple z) (upperTuple z)).det≠0:=by
    rw [original_on_solutions V]
    exact Det
  refine ⟨⟨W.1,W.2,Reg,V⟩,?_⟩
  unfold handleElement
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (pow_ne_zero _ DJ)) (actual_chiralNumerator_nonzero Reg))
    (pow_ne_zero _ (genuine_full_denominator_nonzero W.1 W.2 Reg))

#print axioms actual_split_strip_original_log_det_nonzero
#print axioms actual_split_strict_vacuum_active
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
