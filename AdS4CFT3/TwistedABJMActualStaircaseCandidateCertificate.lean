import AdS4CFT3.TwistedABJMActualStaircasePreconditioner
import AdS4CFT3.TwistedABJMActualOrientedLinkMargin
/-! # A checkable active-root certificate without an assumed inverse

For original finite-rank four-flavor multiplicative Bethe rows, the
local oriented chiral clearance and staircase lower bound control
the transverse operator. Two measured node-sum budgets control
the remaining modes. With a small actual residual and the earlier
true mixed-radial derivative/spacing estimates, the exact inverse
at the candidate center is constructed. The Newton certificate now
requires only scalar inequalities involving explicit microscopic
data, not the existence of a preconditioner. A true full-handle
nonzero Weyl-active vacuum and its relative determinant sector are
then obtained. No assumption is made about all roots or their phases.
-/
noncomputable section
open scoped Classical Topology NNReal
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Metric Set
variable {m k:ℕ}{τ η:ℂ}{Y:Flavors}

theorem actual_staircase_candidate_root_certificate(hk:0<k)
    (U:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)(l:CoeffPoint (m+1))
    {h d K:ℝ}(h0:0≤h)(h16:h≤1/16)(d0:0<d)(d38:d≤3/8)(K0:0≤K)
    (P:actualCompactRadialClearance Y l (d+8*h))(W:actualLogWeylCenterMargin l h)
    (C:∀u,actualMixedDerivativeRowBudget k τ Y l h d u≤K)
    {δ μ ε:ℝ}(δ0:0<δ)(μ0:0≤μ)(ε0:0≤ε)(ε1:ε<1)
    (H:actualStaircaseMargin Y (actualExpCartanLogPoint l) δ)
    (MR:∀i,‖actualTangentEdgeRowSum Y (actualExpCartanLogPoint l) i-
      actualTangentEdgeAverage Y (actualExpCartanLogPoint l)‖≤μ)
    (MC:∀j,‖actualTangentEdgeColumnSum Y (actualExpCartanLogPoint l) j-
      actualTangentEdgeAverage Y (actualExpCartanLogPoint l)‖≤μ)
    (E:‖actualLogMultiplicativeResidual k τ Y l‖≤ε)
    {c:ℝ≥0}(c1:c<1)
    (Q:actualStaircaseResidualInverseConstant k Y l δ μ ε*K≤(c:ℝ))
    (B:actualStaircaseResidualInverseConstant k Y l δ μ ε*ε≤(1-(c:ℝ))*h):
    ∃y∈closedBall l h,ActiveOriginalVacuum k τ Y (actualExpCartanLogPoint y)∧
      ‖y-l‖≤actualStaircaseResidualInverseConstant k Y l δ μ ε*ε/(1-(c:ℝ))∧
      ∀z∈closedBall l h,solutions k τ Y (lowerTuple (actualExpCartanLogPoint z))
        (upperTuple (actualExpCartanLogPoint z))→z=y:=by
  have Reg:=actual_mixed_radial_ball_regular U ny l h0 h16 d0 d38 P l (mem_closedBall_self h0)
  obtain ⟨A,AI,AF,AN⟩:=actual_staircase_construct_residual_preconditioner hk ny l Reg δ0 μ0 ε1 H MR MC E
  have A0:0≤actualStaircaseResidualInverseConstant k Y l δ μ ε:=(norm_nonneg A).trans AN
  have D:‖A (actualLogMultiplicativeResidual k τ Y l)‖≤
      actualStaircaseResidualInverseConstant k Y l δ μ ε*ε:=
    (A.le_opNorm _).trans (mul_le_mul AN E (norm_nonneg _) A0)
  have Q':‖ContinuousLinearMap.id ℂ (CoeffPoint (m+1))-A.comp
      (fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l)‖+‖A‖*K≤(c:ℝ):=by
    rw [AF,sub_self,norm_zero,zero_add]
    exact (mul_le_mul_of_nonneg_right AN K0).trans Q
  obtain ⟨y,hy,V,L,N⟩:=actual_mixed_candidate_active_root_certificate U ny l h0 h16 d0 d38 K0 P W C
    A AI c1 (D.trans B) Q'
  have cpos:0<1-(c:ℝ):=by exact sub_pos.mpr (by exact_mod_cast c1)
  exact ⟨y,hy,V,L.trans (div_le_div_of_nonneg_right D cpos.le),N⟩

theorem actual_staircase_candidate_sector_certificate(hk:0<k)
    (U:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)(l:CoeffPoint (m+1))(T:Complex.exp η=τ)
    {h d K:ℝ}(h0:0≤h)(h16:h≤1/16)(d0:0<d)(d38:d≤3/8)(K0:0≤K)
    (P:actualCompactRadialClearance Y l (d+8*h))(W:actualLogWeylCenterMargin l h)
    (C:∀u,actualMixedDerivativeRowBudget k τ Y l h d u≤K)
    {δ μ ε:ℝ}(δ0:0<δ)(μ0:0≤μ)(ε0:0≤ε)(εhalf:ε≤1/2)
    (H:actualStaircaseMargin Y (actualExpCartanLogPoint l) δ)
    (MR:∀i,‖actualTangentEdgeRowSum Y (actualExpCartanLogPoint l) i-
      actualTangentEdgeAverage Y (actualExpCartanLogPoint l)‖≤μ)
    (MC:∀j,‖actualTangentEdgeColumnSum Y (actualExpCartanLogPoint l) j-
      actualTangentEdgeAverage Y (actualExpCartanLogPoint l)‖≤μ)
    (E:‖actualLogMultiplicativeResidual k τ Y l‖≤ε)
    {c:ℝ≥0}(c1:c<1)
    (Q:actualStaircaseResidualInverseConstant k Y l δ μ ε*K≤(c:ℝ))
    (B:actualStaircaseResidualInverseConstant k Y l δ μ ε*ε≤(1-(c:ℝ))*h)
    (Prec:2*(k:ℝ)*((m+1:ℕ):ℝ)*h+3*((m+1:ℕ):ℝ)*ε<2*Real.pi):
    ∃y∈closedBall l h,ActiveOriginalVacuum k τ Y (actualExpCartanLogPoint y)∧
      ‖y-l‖≤actualStaircaseResidualInverseConstant k Y l δ μ ε*ε/(1-(c:ℝ))∧
      (∃s:ℤ,‖((m+1:ℕ):ℂ)*η+(k:ℂ)*actualRelativeUnwrappedLog (lowerTuple l) (upperTuple l)-
          (s:ℂ)*(2*(Real.pi:ℂ)*I)‖≤3*((m+1:ℕ):ℝ)*ε∧
        actualRootNormalizedDet (Complex.exp (η/k)) (actualExpCartanLogPoint y)=
          Complex.exp ((s:ℂ)*(2*(Real.pi:ℂ)*I)/(k:ℂ)))∧
      ∀z∈closedBall l h,solutions k τ Y (lowerTuple (actualExpCartanLogPoint z))
        (upperTuple (actualExpCartanLogPoint z))→z=y:=by
  have Reg:=actual_mixed_radial_ball_regular U ny l h0 h16 d0 d38 P l (mem_closedBall_self h0)
  have ε1:ε<1:=by linarith
  obtain ⟨A,AI,AF,AN⟩:=actual_staircase_construct_residual_preconditioner hk ny l Reg δ0 μ0 ε1 H MR MC E
  have A0:0≤actualStaircaseResidualInverseConstant k Y l δ μ ε:=(norm_nonneg A).trans AN
  have D:‖A (actualLogMultiplicativeResidual k τ Y l)‖≤
      actualStaircaseResidualInverseConstant k Y l δ μ ε*ε:=
    (A.le_opNorm _).trans (mul_le_mul AN E (norm_nonneg _) A0)
  have Q':‖ContinuousLinearMap.id ℂ (CoeffPoint (m+1))-A.comp
      (fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l)‖+‖A‖*K≤(c:ℝ):=by
    rw [AF,sub_self,norm_zero,zero_add]
    exact (mul_le_mul_of_nonneg_right AN K0).trans Q
  obtain ⟨y,hy,V,L,S,N⟩:=actual_mixed_candidate_active_sector_certificate hk U ny l T h0 h16 d0 d38 K0 P W C
    A AI c1 (D.trans B) Q' εhalf E Prec
  have cpos:0<1-(c:ℝ):=by exact sub_pos.mpr (by exact_mod_cast c1)
  exact ⟨y,hy,V,L.trans (div_le_div_of_nonneg_right D cpos.le),S,N⟩

/-- The local margin in these scalar certificate conditions is the actual
physical value ρσ/(1+R)^2 obtained from four normalized chirals. -/
theorem actual_oriented_compact_candidate_root_certificate(hk:0<k)
    (U:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)(l:CoeffPoint (m+1))
    {h d K:ℝ}(h0:0≤h)(h16:h≤1/16)(d0:0<d)(d38:d≤3/8)(K0:0≤K)
    (P:actualCompactRadialClearance Y l (d+8*h))(W:actualLogWeylCenterMargin l h)
    (C:∀u,actualMixedDerivativeRowBudget k τ Y l h d u≤K)
    {σ ρ R μ ε:ℝ}(σ0:0<σ)(ρ0:0<ρ)(R0:0≤R)(μ0:0≤μ)(ε0:0≤ε)(ε1:ε<1)
    (H:actualCompactOrientedLinks Y (actualExpCartanLogPoint l) σ ρ R)
    (MR:∀i,‖actualTangentEdgeRowSum Y (actualExpCartanLogPoint l) i-
      actualTangentEdgeAverage Y (actualExpCartanLogPoint l)‖≤μ)
    (MC:∀j,‖actualTangentEdgeColumnSum Y (actualExpCartanLogPoint l) j-
      actualTangentEdgeAverage Y (actualExpCartanLogPoint l)‖≤μ)
    (E:‖actualLogMultiplicativeResidual k τ Y l‖≤ε)
    {c:ℝ≥0}(c1:c<1)
    (Q:actualStaircaseResidualInverseConstant k Y l (ρ*σ/(1+R)^2) μ ε*K≤(c:ℝ))
    (B:actualStaircaseResidualInverseConstant k Y l (ρ*σ/(1+R)^2) μ ε*ε≤(1-(c:ℝ))*h):
    ∃y∈closedBall l h,ActiveOriginalVacuum k τ Y (actualExpCartanLogPoint y)∧
      ‖y-l‖≤actualStaircaseResidualInverseConstant k Y l (ρ*σ/(1+R)^2) μ ε*ε/(1-(c:ℝ))∧
      ∀z∈closedBall l h,solutions k τ Y (lowerTuple (actualExpCartanLogPoint z))
        (upperTuple (actualExpCartanLogPoint z))→z=y:=
  actual_staircase_candidate_root_certificate hk U ny l h0 h16 d0 d38 K0 P W C
    (by positivity) μ0 ε0 ε1
    (actual_compact_links_staircase Y (actualExpCartanLogPoint l) U σ0 ρ0 R0 H)
    MR MC E c1 Q B

#print axioms actual_staircase_candidate_sector_certificate
#print axioms actual_oriented_compact_candidate_root_certificate
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
