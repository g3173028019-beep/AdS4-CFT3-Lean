import AdS4CFT3.TwistedABJMActualStaircaseCandidateCertificate
/-! # Mean-mode and preconditioner budgets from actual decaying radial rows

The same actual mixed radial slope envelope used to control the
nonlinear derivative gives a direct center row/column sum bound S.
It follows that the common complex mean has modulus ≤S and each
deviation ≤2S. Thus no separate unknown mean-coupling or exact
complex average is needed in the inverse-free scalar certificate.
The envelope retains the true exponential radial exterior decay;
a uniform count times a worst near-diagonal pole is not required.
-/
noncomputable section
open scoped Classical Topology NNReal
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Metric Set
variable {m k:ℕ}{τ:ℂ}{Y:Flavors}

theorem actual_mixed_center_row_column_bound(U:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)
    (l:CoeffPoint (m+1)){h d S:ℝ}(h0:0≤h)(h16:h≤1/16)(d0:0<d)(d38:d≤3/8)
    (P:actualCompactRadialClearance Y l (d+8*h))
    (B:∀u,actualEdgeBudgetRowSum (actualMixedRadialSlopeBudget l d) u≤S):
    (∀i,‖actualTangentEdgeRowSum Y (actualExpCartanLogPoint l) i‖≤S)∧
    (∀j,‖actualTangentEdgeColumnSum Y (actualExpCartanLogPoint l) j‖≤S):=by
  let z:=actualExpCartanLogPoint l
  have E(i j:Fin (m+1)):‖tangentEdge Y (z (.inr j)/z (.inl i))‖≤actualMixedRadialSlopeBudget l d i j:=
    (actual_mixed_radial_ball_edge_budget U ny l h0 h16 d0 d38 P l (mem_closedBall_self h0) i j).1
  constructor
  · intro i
    unfold actualTangentEdgeRowSum
    calc
      _≤∑j:Fin (m+1),‖tangentEdge Y (z (.inr j)/z (.inl i))‖:=norm_sum_le _ _
      _≤∑j:Fin (m+1),actualMixedRadialSlopeBudget l d i j:=sum_le_sum fun j _=>E i j
      _≤S:=B (.inl i)
  · intro j
    unfold actualTangentEdgeColumnSum
    calc
      _≤∑i:Fin (m+1),‖tangentEdge Y (z (.inr j)/z (.inl i))‖:=norm_sum_le _ _
      _≤∑i:Fin (m+1),actualMixedRadialSlopeBudget l d i j:=sum_le_sum fun i _=>E i j
      _≤S:=B (.inr j)

theorem actual_center_average_bound(Y:Flavors)(z:CoeffPoint (m+1)){S:ℝ}
    (R:∀i,‖actualTangentEdgeRowSum Y z i‖≤S):‖actualTangentEdgeAverage Y z‖≤S:=by
  have N0:0<((m+1:ℕ):ℝ):=by positivity
  unfold actualTangentEdgeAverage
  rw [norm_div,Complex.norm_natCast,div_le_iff₀ N0]
  calc
    _≤∑i:Fin (m+1),‖actualTangentEdgeRowSum Y z i‖:=norm_sum_le _ _
    _≤∑_:Fin (m+1),S:=sum_le_sum fun i _=>R i
    _=_:=by simp;ring

theorem actual_mixed_center_all_mean_budget(U:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)
    (l:CoeffPoint (m+1)){h d S:ℝ}(h0:0≤h)(h16:h≤1/16)(d0:0<d)(d38:d≤3/8)
    (P:actualCompactRadialClearance Y l (d+8*h))
    (B:∀u,actualEdgeBudgetRowSum (actualMixedRadialSlopeBudget l d) u≤S):
    ‖actualTangentEdgeAverage Y (actualExpCartanLogPoint l)‖≤S∧
    (∀i,‖actualTangentEdgeRowSum Y (actualExpCartanLogPoint l) i-
      actualTangentEdgeAverage Y (actualExpCartanLogPoint l)‖≤2*S)∧
    (∀j,‖actualTangentEdgeColumnSum Y (actualExpCartanLogPoint l) j-
      actualTangentEdgeAverage Y (actualExpCartanLogPoint l)‖≤2*S):=by
  obtain ⟨R,C⟩:=actual_mixed_center_row_column_bound U ny l h0 h16 d0 d38 P B
  have M:=actual_center_average_bound Y (actualExpCartanLogPoint l) R
  refine ⟨M,?_,?_⟩
  · intro i
    exact (norm_sub_le _ _).trans (by linarith [R i,M])
  · intro j
    exact (norm_sub_le _ _).trans (by linarith [C j,M])

def actualMixedStaircaseScalarInverse(N k:ℕ)(δ S ε:ℝ):ℝ:=
  actualStaircaseFullInverseConstant N k δ (2*S) S/(1-ε)

theorem actual_mixed_staircase_inverse_const_bound(k:ℕ)(Y:Flavors)(l:CoeffPoint (m+1))
    {δ S ε:ℝ}(A:‖actualTangentEdgeAverage Y (actualExpCartanLogPoint l)‖≤S)(ε1:ε<1):
    actualStaircaseResidualInverseConstant k Y l δ (2*S) ε≤
      actualMixedStaircaseScalarInverse (m+1) k δ S ε:=by
  unfold actualStaircaseResidualInverseConstant actualMixedStaircaseScalarInverse
  apply div_le_div_of_nonneg_right _ (sub_pos.mpr ε1).le
  dsimp only [actualStaircaseFullInverseConstant]
  let a:=actualStaircaseTransverseConstant (m+1) δ
  let b:=2*(2*S)*a*(2+2*(2*S)/k)
  have L:2*‖actualTangentEdgeAverage Y (actualExpCartanLogPoint l)‖/(k:ℝ)≤2*S/(k:ℝ):=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left A (by norm_num)) (Nat.cast_nonneg k)
  have J:1+2*‖actualTangentEdgeAverage Y (actualExpCartanLogPoint l)‖/(k:ℝ)+b≤
      1+2*S/(k:ℝ)+b:=by linarith
  have T:=div_le_div_of_nonneg_right J (Nat.cast_nonneg k)
  change a*(2+2*(2*S)/k)+2/k+(1+2*‖actualTangentEdgeAverage Y (actualExpCartanLogPoint l)‖/k+b)/k≤
    a*(2+2*(2*S)/k)+2/k+(1+2*S/k+b)/k
  linarith

/-- Full scalar candidate certificate once the actual mixed slope row sums
are bounded. The global complex mean is covered by the same budget S. -/
theorem actual_mixed_scalar_staircase_candidate_root_certificate(hk:0<k)
    (U:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)(l:CoeffPoint (m+1))
    {h d K S:ℝ}(h0:0≤h)(h16:h≤1/16)(d0:0<d)(d38:d≤3/8)(K0:0≤K)(S0:0≤S)
    (P:actualCompactRadialClearance Y l (d+8*h))(W:actualLogWeylCenterMargin l h)
    (C:∀u,actualMixedDerivativeRowBudget k τ Y l h d u≤K)
    (M:∀u,actualEdgeBudgetRowSum (actualMixedRadialSlopeBudget l d) u≤S)
    {δ ε:ℝ}(δ0:0<δ)(ε0:0≤ε)(ε1:ε<1)
    (H:actualStaircaseMargin Y (actualExpCartanLogPoint l) δ)
    (E:‖actualLogMultiplicativeResidual k τ Y l‖≤ε)
    {c:ℝ≥0}(c1:c<1)
    (Q:actualMixedStaircaseScalarInverse (m+1) k δ S ε*K≤(c:ℝ))
    (B:actualMixedStaircaseScalarInverse (m+1) k δ S ε*ε≤(1-(c:ℝ))*h):
    ∃y∈closedBall l h,ActiveOriginalVacuum k τ Y (actualExpCartanLogPoint y)∧
      ‖y-l‖≤actualMixedStaircaseScalarInverse (m+1) k δ S ε*ε/(1-(c:ℝ))∧
      ∀z∈closedBall l h,solutions k τ Y (lowerTuple (actualExpCartanLogPoint z))
        (upperTuple (actualExpCartanLogPoint z))→z=y:=by
  obtain ⟨Av,MR,MC⟩:=actual_mixed_center_all_mean_budget U ny l h0 h16 d0 d38 P M
  have A:=actual_mixed_staircase_inverse_const_bound k Y l (δ:=δ) Av ε1
  obtain ⟨y,hy,V,T,N⟩:=actual_staircase_candidate_root_certificate hk U ny l h0 h16 d0 d38 K0 P W C
    δ0 (by positivity:0≤2*S) ε0 ε1 H MR MC E c1
    ((mul_le_mul_of_nonneg_right A K0).trans Q) ((mul_le_mul_of_nonneg_right A ε0).trans B)
  have cpos:0<1-(c:ℝ):=by exact sub_pos.mpr (by exact_mod_cast c1)
  exact ⟨y,hy,V,T.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right A ε0) cpos.le),N⟩

#print axioms actual_mixed_center_all_mean_budget
#print axioms actual_mixed_scalar_staircase_candidate_root_certificate
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
