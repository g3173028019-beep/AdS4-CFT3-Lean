import AdS4CFT3.TwistedABJMActualStaircaseEnergySharp
import AdS4CFT3.TwistedABJMActualMixedCenterMeanBudget
import AdS4CFT3.TwistedABJMActualRadialDensityDerivativeBound
/-! # Improved actual scalar candidate certificate via distinct-edge energy

The true staircase transverse estimate A=16N²/δ replaces the
earlier A=32N³/δ in the exact original mean-mode reconstruction.
The already constructed off-shell true residual inverse is the
same operator; a sharper action bound yields its improved norm.
With S supplied by the true mixed slope row budget, this gives a
sharper sufficient Newton certificate, and S,K may both be computed
from the physical finite radial shell population estimates.
-/
noncomputable section
open scoped Classical Topology NNReal
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Metric Set
variable {m k:ℕ}{τ:ℂ}{Y:Flavors}

def actualQuadraticStaircaseResidualConstant(N k:ℕ)(δ S ε:ℝ):ℝ:=
  let A:=16*(N:ℝ)^2/δ
  (A*(2+4*S/k)+2/k+(1+2*S/k+4*S*A*(2+4*S/k))/k)/(1-ε)

theorem actual_center_row_budget_quadratic_inverse(hk:0<k)(Y:Flavors)(z w:CoeffPoint (m+1))
    {δ S:ℝ}(δ0:0<δ)(S0:0≤S)
    (H:actualStaircaseMargin Y z δ)(Av:‖actualTangentEdgeAverage Y z‖≤S)
    (R:∀i,‖actualTangentEdgeRowSum Y z i-actualTangentEdgeAverage Y z‖≤2*S)
    (C:∀j,‖actualTangentEdgeColumnSum Y z j-actualTangentEdgeAverage Y z‖≤2*S):
    ‖w‖≤(let A:=16*((m+1:ℕ):ℝ)^2/δ
      A*(2+4*S/k)+2/k+(1+2*S/k+4*S*A*(2+4*S/k))/k)*
      ‖actualLogJacobianAction k Y z w‖:=by
  let A:=16*((m+1:ℕ):ℝ)^2/δ
  have A0:0≤A:=by dsimp [A];positivity
  have M:=actual_mean_couplings_from_row_fluctuation (by omega:0<m+1) k Y z
    (show 0≤2*S by positivity) R C
  have L:‖actualLowerLogMean (actualLogJacobianAction k Y z (actualRelativeLogVector 1))‖≤S:=by
    rw [actual_original_relative_unit_lower_mean]
    exact Av
  have P(v:CoeffPoint (m+1))(V:actualZeroNodeMeans v):
      ‖actualLowerLogMean (actualLogJacobianAction k Y z v)‖≤(4*S)*‖v‖:=by
    have T:=M.2 v V
    convert T using 1 <;>ring
  have T:=actual_original_log_inverse_action_reduction (by omega:0<m+1) hk Y z w _ rfl
    A0 (show 0≤2*S by positivity) S0 (show 0≤4*S by positivity)
    (fun v V=>actual_staircase_quadratic_transverse_inverse k Y z v δ0 H V) M.1 L P
  convert T using 1 <;>dsimp [A] <;>ring

theorem actual_quadratic_staircase_residual_bound(hk:0<k)(ny:∀a,Y a≠0)
    (l w:CoeffPoint (m+1))(Reg:actualLogChartRegular Y l)
    {δ S ε:ℝ}(δ0:0<δ)(S0:0≤S)(ε1:ε<1)
    (H:actualStaircaseMargin Y (actualExpCartanLogPoint l) δ)
    (Av:‖actualTangentEdgeAverage Y (actualExpCartanLogPoint l)‖≤S)
    (R:∀i,‖actualTangentEdgeRowSum Y (actualExpCartanLogPoint l) i-
      actualTangentEdgeAverage Y (actualExpCartanLogPoint l)‖≤2*S)
    (C:∀j,‖actualTangentEdgeColumnSum Y (actualExpCartanLogPoint l) j-
      actualTangentEdgeAverage Y (actualExpCartanLogPoint l)‖≤2*S)
    (E:‖actualLogMultiplicativeResidual k τ Y l‖≤ε):
    ‖w‖≤actualQuadraticStaircaseResidualConstant (m+1) k δ S ε*
      ‖fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l w‖:=by
  let z:=actualExpCartanLogPoint l
  let A:ℝ:=16*((m+1:ℕ):ℝ)^2/δ
  let F:=A*(2+4*S/k)+2/k+(1+2*S/k+4*S*A*(2+4*S/k))/k
  have F0:0≤F:=by dsimp [F,A];positivity
  calc
    _≤F*‖actualLogJacobianAction k Y z w‖:=
      actual_center_row_budget_quadratic_inverse hk Y z w δ0 S0 H Av R C
    _≤F*(‖fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l w‖/(1-ε)):=
      mul_le_mul_of_nonneg_left (actual_offshell_log_action_bound_by_residual ny l w Reg ε1 E) F0
    _=_:=by unfold actualQuadraticStaircaseResidualConstant;dsimp [F,A];ring

theorem actual_quadratic_staircase_preconditioner(hk:0<k)(ny:∀a,Y a≠0)
    (l:CoeffPoint (m+1))(Reg:actualLogChartRegular Y l)
    {δ S ε:ℝ}(δ0:0<δ)(S0:0≤S)(ε1:ε<1)
    (H:actualStaircaseMargin Y (actualExpCartanLogPoint l) δ)
    (Av:‖actualTangentEdgeAverage Y (actualExpCartanLogPoint l)‖≤S)
    (R:∀i,‖actualTangentEdgeRowSum Y (actualExpCartanLogPoint l) i-
      actualTangentEdgeAverage Y (actualExpCartanLogPoint l)‖≤2*S)
    (C:∀j,‖actualTangentEdgeColumnSum Y (actualExpCartanLogPoint l) j-
      actualTangentEdgeAverage Y (actualExpCartanLogPoint l)‖≤2*S)
    (E:‖actualLogMultiplicativeResidual k τ Y l‖≤ε):
    ∃B:CoeffPoint (m+1)→L[ℂ]CoeffPoint (m+1),
      Function.Injective B∧B.comp (fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l)=ContinuousLinearMap.id ℂ _∧
      ‖B‖≤actualQuadraticStaircaseResidualConstant (m+1) k δ S ε:=by
  obtain ⟨B,BI,BC,BN⟩:=actual_staircase_construct_residual_preconditioner hk ny l Reg δ0
    (show 0≤2*S by positivity) ε1 H R C E
  let D:=fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l
  have BCv(w:CoeffPoint (m+1)):B (D w)=w:=by
    change B.comp D w=ContinuousLinearMap.id ℂ _ w
    rw [BC]
  have DBv(v:CoeffPoint (m+1)):D (B v)=v:=BI (BCv (B v))
  have c0:0≤actualQuadraticStaircaseResidualConstant (m+1) k δ S ε:=by
    unfold actualQuadraticStaircaseResidualConstant
    positivity
  have CBound(v:CoeffPoint (m+1)):‖B v‖≤actualQuadraticStaircaseResidualConstant (m+1) k δ S ε*‖v‖:=by
    have T:=actual_quadratic_staircase_residual_bound hk ny l (B v) Reg δ0 S0 ε1 H Av R C E
    change ‖B v‖≤_*‖D (B v)‖ at T
    simpa only [DBv] using T
  exact ⟨B,BI,BC,ContinuousLinearMap.opNorm_le_bound _ c0 CBound⟩

theorem actual_quadratic_shell_candidate(hk:0<k)(U:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)
    (l:CoeffPoint (m+1)){h d δ ε Bp:ℝ}
    (h0:0≤h)(h16:h≤1/16)(d0:0<d)(d38:d≤3/8)(δ0:0<δ)(ε0:0≤ε)(ε1:ε<1)(Bp0:0≤Bp)
    (P:actualCompactRadialClearance Y l (d+8*h))(W:actualLogWeylCenterMargin l h)
    (Count:actualRadialRowShellPopulationBound l Bp)
    (H:actualStaircaseMargin Y (actualExpCartanLogPoint l) δ)
    (E:‖actualLogMultiplicativeResidual k τ Y l‖≤ε)
    (G:h*((k:ℝ)+2*actualShellSlopeSumBudget Bp d)≤1)
    {c:ℝ≥0}(c1:c<1)
    (Q:actualQuadraticStaircaseResidualConstant (m+1) k δ (actualShellSlopeSumBudget Bp d) ε*
      (2*(1+ε)*h*((k:ℝ)+2*actualShellSlopeSumBudget Bp d)^2+
        2*(1+ε)*actualShellChangeSumBudget Bp h d)≤(c:ℝ))
    (R:actualQuadraticStaircaseResidualConstant (m+1) k δ (actualShellSlopeSumBudget Bp d) ε*ε≤(1-(c:ℝ))*h):
    ∃y∈closedBall l h,ActiveOriginalVacuum k τ Y (actualExpCartanLogPoint y)∧
      ‖y-l‖≤actualQuadraticStaircaseResidualConstant (m+1) k δ (actualShellSlopeSumBudget Bp d) ε*ε/(1-(c:ℝ))∧
      ∀z∈closedBall l h,solutions k τ Y (lowerTuple (actualExpCartanLogPoint z))
        (upperTuple (actualExpCartanLogPoint z))→z=y:=by
  let S:=actualShellSlopeSumBudget Bp d
  let K:=2*(1+ε)*h*((k:ℝ)+2*S)^2+2*(1+ε)*actualShellChangeSumBudget Bp h d
  let A:=actualQuadraticStaircaseResidualConstant (m+1) k δ S ε
  have den:0<1-Real.exp (-1):=sub_pos.mpr (by rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr (by norm_num))
  have S0:0≤S:=by unfold S actualShellSlopeSumBudget;positivity
  have K0:0≤K:=by unfold K actualShellChangeSumBudget;positivity
  have M(u:CoeffIndex (m+1)):actualEdgeBudgetRowSum (actualMixedRadialSlopeBudget l d) u≤S:=
    (actual_mixed_row_budgets_from_shell_population l Bp0 h0 d0 d38 Count u).1
  obtain ⟨Av,MR,MC⟩:=actual_mixed_center_all_mean_budget U ny l h0 h16 d0 d38 P M
  have Reg:=actual_mixed_radial_ball_regular U ny l h0 h16 d0 d38 P l (mem_closedBall_self h0)
  have Rows(u:CoeffIndex (m+1)):‖trueRows k τ Y (actualExpCartanLogPoint l) u‖≤1+ε:=by
    let a:=trueRows k τ Y (actualExpCartanLogPoint l) u
    have N:‖a-1‖≤ε:=(norm_le_pi_norm (actualLogMultiplicativeResidual k τ Y l) u).trans E
    change ‖a‖≤_
    calc
      _=‖(a-1)+1‖:=by congr 1;ring
      _≤‖a-1‖+‖(1:ℂ)‖:=norm_add_le _ _
      _≤_:=by rw [norm_one];linarith
  have CB(u:CoeffIndex (m+1)):actualMixedDerivativeRowBudget k τ Y l h d u≤K:=
    actual_shell_derivative_row_budget l Bp0 h0 d0 d38 (by positivity) Count G Rows u
  obtain ⟨X,XI,XC,XN⟩:=actual_quadratic_staircase_preconditioner hk ny l Reg δ0 S0 ε1 H Av MR MC E
  have A0:0≤A:=(norm_nonneg X).trans XN
  have D:‖X (actualLogMultiplicativeResidual k τ Y l)‖≤A*ε:=
    (X.le_opNorm _).trans (mul_le_mul XN E (norm_nonneg _) A0)
  have Q':‖ContinuousLinearMap.id ℂ (CoeffPoint (m+1))-X.comp
      (fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l)‖+‖X‖*K≤(c:ℝ):=by
    rw [XC,sub_self,norm_zero,zero_add]
    exact (mul_le_mul_of_nonneg_right XN K0).trans Q
  obtain ⟨y,hy,V,F,N⟩:=actual_mixed_candidate_active_root_certificate U ny l h0 h16 d0 d38 K0 P W CB
    X XI c1 (D.trans R) Q'
  have cpos:0<1-(c:ℝ):=sub_pos.mpr (by exact_mod_cast c1)
  exact ⟨y,hy,V,F.trans (div_le_div_of_nonneg_right D cpos.le),N⟩

#print axioms actual_quadratic_staircase_preconditioner
#print axioms actual_quadratic_shell_candidate
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
