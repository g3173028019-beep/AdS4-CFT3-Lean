import AdS4CFT3.TwistedABJMActualMixedRadialBallBudget
import AdS4CFT3.TwistedABJMActualLogRowGronwallBudget
/-! # Radial row-resolved finite candidate certificate for genuine active roots

The previous center-only certificate pays a uniform worst-edge factor
for the full N letters in each row. For unit physical fugacities, use
the actual mixed radial near/far budgets mᵢⱼ and eᵢⱼ and define
 S_u=∑ mᵢⱼ, T_u=∑eᵢⱼ along the original row,
 E_u=|P_u(l)| [exp(h(k+2S_u))−1].
The actual derivative ball is bounded by
 K≥E_u(k+2S_u)+2 |P_u(l)| T_u for every u.
Every term is finite candidate data, sensitive to the radial distribution,
with explicit compact-divisor clearance and same-node Weyl distance.
A measured inverse defect plus ||B||K giving c<1 certifies the nearby
actual active solution and optional true determinant sector. This is
a sharpened quantitative sufficient criterion, not an automatic
proof of the large-N saddle approximation.
-/
noncomputable section
open scoped Classical Topology NNReal
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Set Metric
variable {N k:ℕ}{τ η:ℂ}{Y:Flavors}

def actualMixedRowChangeBudget(k:ℕ)(τ:ℂ)(Y:Flavors)(l:CoeffPoint N)(h d:ℝ)(u:CoeffIndex N):ℝ:=
  ‖trueRows k τ Y (actualExpCartanLogPoint l) u‖*
    (Real.exp (((k:ℝ)+2*actualEdgeBudgetRowSum (actualMixedRadialSlopeBudget l d) u)*h)-1)

def actualMixedDerivativeRowBudget(k:ℕ)(τ:ℂ)(Y:Flavors)(l:CoeffPoint N)(h d:ℝ)(u:CoeffIndex N):ℝ:=
  actualMixedRowChangeBudget k τ Y l h d u*
      ((k:ℝ)+2*actualEdgeBudgetRowSum (actualMixedRadialSlopeBudget l d) u)+
    2*‖trueRows k τ Y (actualExpCartanLogPoint l) u‖*
      actualEdgeBudgetRowSum (actualMixedRadialSlopeChangeBudget l h d) u

theorem actual_mixed_candidate_derivative_ball_bound(U:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)
    (l:CoeffPoint N){h d K:ℝ}(h0:0≤h)(h16:h≤1/16)(d0:0<d)(d38:d≤3/8)(K0:0≤K)
    (P:actualCompactRadialClearance Y l (d+8*h))
    (C:∀u,actualMixedDerivativeRowBudget k τ Y l h d u≤K):
    ∀w∈closedBall l h,‖fderiv ℂ (actualLogMultiplicativeResidual k τ Y) w-
      fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l‖≤K:=by
  intro w hw
  have R:=actual_mixed_radial_ball_regular U ny l h0 h16 d0 d38 P
  have Z:=actual_mixed_radial_ball_edge_budget U ny l h0 h16 d0 d38 P
  let A(u:CoeffIndex N):ℝ:=‖trueRows k τ Y (actualExpCartanLogPoint l) u‖
  have M:∀y∈closedBall l h,∀i j,‖actualLogSlopeAt Y (actualExpCartanLogPoint y) i j‖≤actualMixedRadialSlopeBudget l d i j:=
    fun y hy i j=>(Z y hy i j).1
  have E(u:CoeffIndex N):‖trueRows k τ Y (actualExpCartanLogPoint w) u-trueRows k τ Y (actualExpCartanLogPoint l) u‖≤
      actualMixedRowChangeBudget k τ Y l h d u:=
    actual_log_row_nonuniform_gronwall_change ny l w h0 hw R (actualMixedRadialSlopeBudget l d) M u
  exact actual_log_derivative_nonuniform_budget ny w l (R w hw) (R l (mem_closedBall_self h0))
    (actualMixedRadialSlopeBudget l d) (actualMixedRadialSlopeChangeBudget l h d)
    A (actualMixedRowChangeBudget k τ Y l h d)
    (fun i j=>(Z w hw i j).1) (fun i j=>(Z w hw i j).2) (fun _=>le_rfl) E K0 C

theorem actual_mixed_candidate_preconditioned_margin(U:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)
    (l:CoeffPoint N){h d K:ℝ}(h0:0≤h)(h16:h≤1/16)(d0:0<d)(d38:d≤3/8)(K0:0≤K)
    (P:actualCompactRadialClearance Y l (d+8*h))
    (C:∀u,actualMixedDerivativeRowBudget k τ Y l h d u≤K)
    (B:CoeffPoint N→L[ℂ]CoeffPoint N){c:ℝ≥0}
    (Q:‖ContinuousLinearMap.id ℂ (CoeffPoint N)-B.comp
      (fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l)‖+‖B‖*K≤(c:ℝ)):
    ∀w∈closedBall l h,‖ContinuousLinearMap.id ℂ (CoeffPoint N)-B.comp
      (fderiv ℂ (actualLogMultiplicativeResidual k τ Y) w)‖₊≤c:=by
  intro w hw
  have H:=actual_mixed_candidate_derivative_ball_bound U ny l h0 h16 d0 d38 K0 P C w hw
  have E:‖ContinuousLinearMap.id ℂ (CoeffPoint N)-B.comp
      (fderiv ℂ (actualLogMultiplicativeResidual k τ Y) w)‖≤(c:ℝ):=
    (preconditioned_derivative_change_from_center B _ _ H).trans Q
  exact_mod_cast E

theorem actual_mixed_candidate_active_root_certificate(U:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)
    (l:CoeffPoint N){h d K:ℝ}(h0:0≤h)(h16:h≤1/16)(d0:0<d)(d38:d≤3/8)(K0:0≤K)
    (P:actualCompactRadialClearance Y l (d+8*h))
    (W:actualLogWeylCenterMargin l h)
    (C:∀u,actualMixedDerivativeRowBudget k τ Y l h d u≤K)
    (B:CoeffPoint N→L[ℂ]CoeffPoint N)(BI:Function.Injective B){c:ℝ≥0}(c1:c<1)
    (D:‖B (actualLogMultiplicativeResidual k τ Y l)‖≤(1-(c:ℝ))*h)
    (Q:‖ContinuousLinearMap.id ℂ (CoeffPoint N)-B.comp
      (fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l)‖+‖B‖*K≤(c:ℝ)):
    ∃y∈closedBall l h,ActiveOriginalVacuum k τ Y (actualExpCartanLogPoint y)∧
      ‖y-l‖≤‖B (actualLogMultiplicativeResidual k τ Y l)‖/(1-(c:ℝ))∧
      ∀z∈closedBall l h,solutions k τ Y (lowerTuple (actualExpCartanLogPoint z))
        (upperTuple (actualExpCartanLogPoint z))→z=y:=
  actual_log_candidate_active_root_certificate ny l h0 c1 B BI D
    (actual_mixed_radial_ball_regular U ny l h0 h16 d0 d38 P)
    (actual_log_weyl_margin_distinct_ball l (by linarith) W)
    (actual_mixed_candidate_preconditioned_margin U ny l h0 h16 d0 d38 K0 P C B Q)

theorem actual_mixed_candidate_active_sector_certificate(hk:0<k)(U:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)
    (l:CoeffPoint N)(T:Complex.exp η=τ){h d K:ℝ}(h0:0≤h)(h16:h≤1/16)(d0:0<d)(d38:d≤3/8)(K0:0≤K)
    (P:actualCompactRadialClearance Y l (d+8*h))
    (W:actualLogWeylCenterMargin l h)
    (C:∀u,actualMixedDerivativeRowBudget k τ Y l h d u≤K)
    (B:CoeffPoint N→L[ℂ]CoeffPoint N)(BI:Function.Injective B){c:ℝ≥0}(c1:c<1)
    (D:‖B (actualLogMultiplicativeResidual k τ Y l)‖≤(1-(c:ℝ))*h)
    (Q:‖ContinuousLinearMap.id ℂ (CoeffPoint N)-B.comp
      (fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l)‖+‖B‖*K≤(c:ℝ))
    {ε:ℝ}(εhalf:ε≤1/2)(Err:‖actualLogMultiplicativeResidual k τ Y l‖≤ε)
    (Prec:2*(k:ℝ)*(N:ℝ)*h+3*(N:ℝ)*ε<2*Real.pi):
    ∃y∈closedBall l h,ActiveOriginalVacuum k τ Y (actualExpCartanLogPoint y)∧
      ‖y-l‖≤‖B (actualLogMultiplicativeResidual k τ Y l)‖/(1-(c:ℝ))∧
      (∃m:ℤ,‖(N:ℂ)*η+(k:ℂ)*actualRelativeUnwrappedLog (lowerTuple l) (upperTuple l)-
          (m:ℂ)*(2*(Real.pi:ℂ)*I)‖≤3*(N:ℝ)*ε∧
        actualRootNormalizedDet (Complex.exp (η/k)) (actualExpCartanLogPoint y)=
          Complex.exp ((m:ℂ)*(2*(Real.pi:ℂ)*I)/(k:ℂ)))∧
      ∀z∈closedBall l h,solutions k τ Y (lowerTuple (actualExpCartanLogPoint z))
        (upperTuple (actualExpCartanLogPoint z))→z=y:=
  actual_log_candidate_active_sector_certificate hk ny l T h0 c1 B BI D
    (actual_mixed_radial_ball_regular U ny l h0 h16 d0 d38 P)
    (actual_log_weyl_margin_distinct_ball l (by linarith) W)
    (actual_mixed_candidate_preconditioned_margin U ny l h0 h16 d0 d38 K0 P C B Q)
    εhalf Err Prec

#print axioms actual_mixed_candidate_active_root_certificate
#print axioms actual_mixed_candidate_active_sector_certificate
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
