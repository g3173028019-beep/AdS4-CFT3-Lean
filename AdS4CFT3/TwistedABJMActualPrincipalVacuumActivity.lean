import AdS4CFT3.TwistedABJMActualPrincipalBranchInjectivity
import AdS4CFT3.TwistedABJMActualAdmittanceCandidateCertificate
/-! The strict actual principal-strip four-angle derivative is dissipative and has
trivial kernel at nonzero actual CS level, so every original regular Weyl-distinct
vacuum in this strip has a nonzero genuine microscopic handle. -/
noncomputable section
open scoped Classical Topology NNReal Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Metric Set Matrix
variable {N k:ℕ}{η:ℂ}{θ:Fin 4→ℝ}
theorem actual_principal_strip_original_regular(θ:Fin 4→ℝ)(l:CoeffPoint N)
    (H:actualPrincipalCartanStrip θ l):actualLogChartRegular (actualPhysicalAngleFugacity θ) l:=by
  refine ⟨fun _=>Complex.exp_ne_zero _,fun _=>Complex.exp_ne_zero _,?_⟩
  intro i j
  change regular (actualPhysicalAngleFugacity θ) (Complex.exp (l (.inr j))/Complex.exp (l (.inl i)))
  rw [←Complex.exp_sub]
  exact actual_principal_log_edge_regular θ _ (H i j)

attribute [local irreducible] tangentEdge in
theorem actual_principal_strip_original_log_det_nonzero(hk:0<k)(θ:Fin 4→ℝ)(l:CoeffPoint N)
    (H:actualPrincipalCartanStrip θ l):
    (originalLogJacobian (k:ℂ) (actualPhysicalAngleFugacity θ)
      (lowerTuple (actualExpCartanLogPoint l)) (upperTuple (actualExpCartanLogPoint l))).det≠0:=by
  let g(i j:Fin N):ℂ:=tangentEdge (actualPhysicalAngleFugacity θ)
    (Complex.exp (l (.inr j))/Complex.exp (l (.inl i)))
  change (edgeJacobian (k:ℂ) g).det≠0
  intro E
  obtain ⟨v,nz,K⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr E
  have D(i j:Fin N):0< -(g i j).im:=by
    dsimp [g]
    rw [←Complex.exp_sub]
    exact actual_principal_log_edge_strict_dissipation θ _ (H i j)
  exact nz (actual_strict_edge_action_kernel hk g v D K)

set_option maxHeartbeats 500000 in
theorem actual_principal_strict_vacuum_active(hk:0<k)(η:ℂ)(θ:Fin 4→ℝ)(l:CoeffPoint N)
    (H:actualPrincipalCartanStrip θ l)(W:actualLogChartDistinct l)
    (V:solutions k (Complex.exp η) (actualPhysicalAngleFugacity θ)
      (lowerTuple (actualExpCartanLogPoint l)) (upperTuple (actualExpCartanLogPoint l))):
    ActiveOriginalVacuum k (Complex.exp η) (actualPhysicalAngleFugacity θ) (actualExpCartanLogPoint l):=by
  let z:=actualExpCartanLogPoint l
  let Y:=actualPhysicalAngleFugacity θ
  have Reg:=actual_principal_strip_original_regular θ l H
  have Det:(originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z)).det≠0:=
    actual_principal_strip_original_log_det_nonzero hk θ l H
  have DJ:(originalJacobian k (Complex.exp η) Y (lowerTuple z) (upperTuple z)).det≠0:=by
    rw [original_on_solutions V]
    exact Det
  refine ⟨⟨W.1,W.2,Reg,V⟩,?_⟩
  unfold handleElement
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (pow_ne_zero _ DJ)) (actual_chiralNumerator_nonzero Reg))
    (pow_ne_zero _ (genuine_full_denominator_nonzero W.1 W.2 Reg))

#print axioms actual_principal_strict_vacuum_active
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
