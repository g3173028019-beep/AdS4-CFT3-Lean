import AdS4CFT3.TwistedABJMActualCandidateCenterMargins
import AdS4CFT3.TwistedABJMActualLogRootSectorCertificate
/-! # Fully center-data quantitative certificate for actual active Bethe roots

Only finite candidate measurements enter: actual normalized chiral
letter moduli/clearances, same-node Weyl distances, the actual original
multiplicative rows, the original off-shell Jacobian and a proposed
injective preconditioner. The explicit finite budget controls the
whole derivative ball without an extra uniform derivative premise.

A conservative choice is
  a=4rL/d,
  b=(1+2kr)(1+a)^(4N)-1,
  M=4(1+4r)L/d, δ=16rL/d²,
  K=R b(k+2NM)+2NRδ.
If the center preconditioned derivative defect plus ||B|| K is at most
c<1, and the center correction is at most (1-c)r, an actual active
physical root exists uniquely in the labelled chart ball. This does
not imply that large-N continuum trial profiles meet these inequalities.
-/
noncomputable section
open scoped Classical Topology NNReal
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Metric Complex
variable {N k:ℕ}{τ:ℂ}{Y:Flavors}

def actualCandidateRowGrowthBudget(N k:ℕ)(r L d:ℝ):ℝ:=
  (1+2*(k:ℝ)*r)*(1+4*r*L/d)^(4*N)-1

def actualCandidateDerivativeBudget(N k:ℕ)(r L d A:ℝ):ℝ:=
  A*actualCandidateRowGrowthBudget N k r L d*
      ((k:ℝ)+2*(N:ℝ)*(4*(1+4*r)*L/d))+
    2*(N:ℝ)*A*(16*r*L/d^2)

theorem actual_candidate_row_growth_nonnegative(N k:ℕ){r L d:ℝ}
    (r0:0≤r)(L0:0≤L)(d0:0<d):
    0≤actualCandidateRowGrowthBudget N k r L d:=by
  unfold actualCandidateRowGrowthBudget
  have A:1≤1+2*(k:ℝ)*r:=by
    have H:0≤2*(k:ℝ)*r:=by positivity
    linarith
  have B:1≤1+4*r*L/d:=by
    have H:0≤4*r*L/d:=by positivity
    linarith
  have P:1≤(1+4*r*L/d)^(4*N):=one_le_pow₀ B
  exact sub_nonneg.mpr (by simpa only [one_mul] using mul_le_mul A P zero_le_one (by linarith))

theorem actual_candidate_derivative_budget_nonnegative(N k:ℕ){r L d A:ℝ}
    (r0:0≤r)(L0:0≤L)(d0:0<d)(A0:0≤A):
    0≤actualCandidateDerivativeBudget N k r L d A:=by
  unfold actualCandidateDerivativeBudget
  have H:=actual_candidate_row_growth_nonnegative N k r0 L0 d0
  positivity

theorem actual_candidate_derivative_ball_bound(ny:∀a,Y a≠0)(nt:τ≠0)
    (l:CoeffPoint N){r L d A:ℝ}(r0:0≤r)(rhalf:r≤1/2)
    (kr:(k:ℝ)*r≤1)(L0:0≤L)(d0:0<d)(A0:0≤A)
    (M:actualCandidateLetterBound Y l L)
    (P:actualCandidateDivisorClearance Y l (d+4*r*L))
    (S:∀u,‖trueRows k τ Y (actualExpCartanLogPoint l) u‖≤A):
    ∀w∈closedBall l r,‖fderiv ℂ (actualLogMultiplicativeResidual k τ Y) w-
      fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l‖≤
      actualCandidateDerivativeBudget N k r L d A:=by
  intro w hw
  have C:=actual_center_clearance_controls_ball l w r0 rhalf L0 hw M P
  have R:=actual_log_positive_clearance_regular ny l d0 C.1
  have R':=actual_log_positive_clearance_regular ny w d0 C.2
  have clear(i j:Fin N)(a:Fin 4):d≤‖1-normalizedLetter Y (actualLogChartRatio l (.inl i) (.inr j)) a‖ ∧
      d≤‖1-normalizedLetter Y (actualLogChartRatio w (.inl i) (.inr j)) a‖:=
    ⟨C.1 i j a,C.2 i j a⟩
  have B:=actual_chiral_slope_log_ball_budgets ny l w rhalf hw R R' L0 d0 M clear
  let b:=actualCandidateRowGrowthBudget N k r L d
  have b0:0≤b:=actual_candidate_row_growth_nonnegative N k r0 L0 d0
  have rowrel(u:CoeffIndex N):‖trueRows k τ Y (actualExpCartanLogPoint w) u/
      trueRows k τ Y (actualExpCartanLogPoint l) u-1‖≤b:=
    actual_log_row_relative_perturbation ny nt l w rhalf kr hw R R' L0 d0 M clear u
  have E:=actual_log_row_absolute_change_from_relative ny nt l w R A0 S rowrel
  exact actual_log_residual_derivative_difference_budget ny w l R' R
    (show 0≤4*(1+4*r)*L/d by positivity) (show 0≤16*r*L/d^2 by positivity)
    (mul_nonneg A0 b0) A0 B.1 B.2 S E

theorem preconditioned_derivative_change_from_center {E:Type*}
    [NormedAddCommGroup E][NormedSpace ℂ E](B D D₀:E→L[ℂ]E)
    {K:ℝ}(H:‖D-D₀‖≤K):
    ‖ContinuousLinearMap.id ℂ E-B.comp D‖≤
      ‖ContinuousLinearMap.id ℂ E-B.comp D₀‖+‖B‖*K:=by
  let C:=ContinuousLinearMap.id ℂ E
  have A:C-B.comp D=(C-B.comp D₀)+B.comp (D₀-D):=by
    rw [ContinuousLinearMap.comp_sub]
    abel
  change ‖C-B.comp D‖≤‖C-B.comp D₀‖+‖B‖*K
  rw [A]
  calc
    _≤‖C-B.comp D₀‖+‖B.comp (D₀-D)‖:=norm_add_le _ _
    _≤_:=add_le_add_right ((B.opNorm_comp_le (D₀-D)).trans
      (mul_le_mul_of_nonneg_left (by rw [norm_sub_rev];exact H) (norm_nonneg _))) _

theorem actual_candidate_preconditioned_ball_margin(ny:∀a,Y a≠0)(nt:τ≠0)
    (l:CoeffPoint N){r L d A:ℝ}(r0:0≤r)(rhalf:r≤1/2)
    (kr:(k:ℝ)*r≤1)(L0:0≤L)(d0:0<d)(A0:0≤A)
    (M:actualCandidateLetterBound Y l L)
    (P:actualCandidateDivisorClearance Y l (d+4*r*L))
    (S:∀u,‖trueRows k τ Y (actualExpCartanLogPoint l) u‖≤A)
    (B:CoeffPoint N→L[ℂ]CoeffPoint N){c:ℝ≥0}
    (C:‖ContinuousLinearMap.id ℂ (CoeffPoint N)-B.comp
      (fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l)‖+
        ‖B‖*actualCandidateDerivativeBudget N k r L d A≤(c:ℝ)):
    ∀w∈closedBall l r,‖ContinuousLinearMap.id ℂ (CoeffPoint N)-B.comp
      (fderiv ℂ (actualLogMultiplicativeResidual k τ Y) w)‖₊≤c:=by
  intro w hw
  have K:=actual_candidate_derivative_ball_bound ny nt l r0 rhalf kr L0 d0 A0 M P S w hw
  have H:‖ContinuousLinearMap.id ℂ (CoeffPoint N)-B.comp
      (fderiv ℂ (actualLogMultiplicativeResidual k τ Y) w)‖≤(c:ℝ):=
    (preconditioned_derivative_change_from_center B _ _ K).trans C
  exact_mod_cast H

theorem actual_finite_candidate_active_root_certificate(ny:∀a,Y a≠0)(nt:τ≠0)
    (l:CoeffPoint N){r L d A:ℝ}(r0:0≤r)(rhalf:r≤1/2)
    (kr:(k:ℝ)*r≤1)(L0:0≤L)(d0:0<d)(A0:0≤A)
    (M:actualCandidateLetterBound Y l L)
    (P:actualCandidateDivisorClearance Y l (d+4*r*L))
    (W:actualLogWeylCenterMargin l r)
    (S:∀u,‖trueRows k τ Y (actualExpCartanLogPoint l) u‖≤A)
    (B:CoeffPoint N→L[ℂ]CoeffPoint N)(BI:Function.Injective B){c:ℝ≥0}(c1:c<1)
    (D:‖B (actualLogMultiplicativeResidual k τ Y l)‖≤(1-(c:ℝ))*r)
    (C:‖ContinuousLinearMap.id ℂ (CoeffPoint N)-B.comp
      (fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l)‖+
        ‖B‖*actualCandidateDerivativeBudget N k r L d A≤(c:ℝ)):
    ∃y∈closedBall l r,ActiveOriginalVacuum k τ Y (actualExpCartanLogPoint y)∧
      ‖y-l‖≤‖B (actualLogMultiplicativeResidual k τ Y l)‖/(1-(c:ℝ))∧
      ∀z∈closedBall l r,solutions k τ Y (lowerTuple (actualExpCartanLogPoint z))
        (upperTuple (actualExpCartanLogPoint z))→z=y:=by
  have R(w:CoeffPoint N)(hw:w∈closedBall l r):actualLogChartRegular Y w:=
    actual_log_positive_clearance_regular ny w d0 (actual_center_clearance_controls_ball l w r0 rhalf L0 hw M P).2
  exact actual_log_candidate_active_root_certificate ny l r0 c1 B BI D R
    (actual_log_weyl_margin_distinct_ball l rhalf W)
    (actual_candidate_preconditioned_ball_margin ny nt l r0 rhalf kr L0 d0 A0 M P S B C)

theorem actual_finite_candidate_active_sector_certificate(hk:0<k)(ny:∀a,Y a≠0)(nt:τ≠0)
    (l:CoeffPoint N){η:ℂ}(T:Complex.exp η=τ){r L d A:ℝ}(r0:0≤r)(rhalf:r≤1/2)
    (kr:(k:ℝ)*r≤1)(L0:0≤L)(d0:0<d)(A0:0≤A)
    (M:actualCandidateLetterBound Y l L)
    (P:actualCandidateDivisorClearance Y l (d+4*r*L))
    (W:actualLogWeylCenterMargin l r)
    (S:∀u,‖trueRows k τ Y (actualExpCartanLogPoint l) u‖≤A)
    (B:CoeffPoint N→L[ℂ]CoeffPoint N)(BI:Function.Injective B){c:ℝ≥0}(c1:c<1)
    (D:‖B (actualLogMultiplicativeResidual k τ Y l)‖≤(1-(c:ℝ))*r)
    (C:‖ContinuousLinearMap.id ℂ (CoeffPoint N)-B.comp
      (fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l)‖+
        ‖B‖*actualCandidateDerivativeBudget N k r L d A≤(c:ℝ))
    {ε:ℝ}(εhalf:ε≤1/2)(Err:‖actualLogMultiplicativeResidual k τ Y l‖≤ε)
    (Prec:2*(k:ℝ)*(N:ℝ)*r+3*(N:ℝ)*ε<2*Real.pi):
    ∃y∈closedBall l r,ActiveOriginalVacuum k τ Y (actualExpCartanLogPoint y)∧
      ‖y-l‖≤‖B (actualLogMultiplicativeResidual k τ Y l)‖/(1-(c:ℝ))∧
      (∃m:ℤ,‖(N:ℂ)*η+(k:ℂ)*actualRelativeUnwrappedLog (lowerTuple l) (upperTuple l)-
          (m:ℂ)*(2*(Real.pi:ℂ)*I)‖≤3*(N:ℝ)*ε∧
        actualRootNormalizedDet (Complex.exp (η/k)) (actualExpCartanLogPoint y)=
          Complex.exp ((m:ℂ)*(2*(Real.pi:ℂ)*I)/(k:ℂ)))∧
      ∀z∈closedBall l r,solutions k τ Y (lowerTuple (actualExpCartanLogPoint z))
        (upperTuple (actualExpCartanLogPoint z))→z=y:=by
  have R(w:CoeffPoint N)(hw:w∈closedBall l r):actualLogChartRegular Y w:=
    actual_log_positive_clearance_regular ny w d0 (actual_center_clearance_controls_ball l w r0 rhalf L0 hw M P).2
  exact actual_log_candidate_active_sector_certificate hk ny l T r0 c1 B BI D R
    (actual_log_weyl_margin_distinct_ball l rhalf W)
    (actual_candidate_preconditioned_ball_margin ny nt l r0 rhalf kr L0 d0 A0 M P S B C)
    εhalf Err Prec

#print axioms actual_finite_candidate_active_root_certificate
#print axioms actual_finite_candidate_active_sector_certificate
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
