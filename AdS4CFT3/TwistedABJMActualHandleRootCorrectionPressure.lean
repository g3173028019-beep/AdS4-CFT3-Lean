import AdS4CFT3.TwistedABJMActualHandleLogFactorStability
import AdS4CFT3.TwistedABJMActualDeterminantRootCorrectionPressure
/-! # Pressure-subleading stability of the entire original handle

The genuine original handle (including both Weyl products, all four
chiral factors and the true radial monomial) at two matter-regular
distinct log points has subleading log-modulus difference on the
N√N scale if they share a rank-wise preconditioner of fixed defect
c<1, sup-log correction h_N and all actual relative factor errors
q_C,N,q_W,N satisfy √N h_N, √N q_C,N, √N q_W,N→0.
The full handle is nonzero from the strict preconditioner margin.

This theorem transfers a candidate original handle pressure to its
certified true root under explicit accuracy conditions. It is not an
assertion that a particular continuum trial satisfies the conditions,
nor does it control the phase-cancellation gap of the full index.
-/
noncomputable section
open scoped Classical Topology NNReal
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Filter

theorem actual_preconditioned_original_det_nonzero
    {N k:ℕ}{τ:ℂ}{Y:Flavors}(ny:∀a,Y a≠0)
    (l:CoeffPoint N)(R:actualLogChartRegular Y l)
    (B:CoeffPoint N→L[ℂ]CoeffPoint N){c:ℝ≥0}(c1:c<1)
    (Q:‖ContinuousLinearMap.id ℂ (CoeffPoint N)-B.comp
      (fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l)‖₊≤c):
    (originalJacobian k τ Y (lowerTuple (actualExpCartanLogPoint l)) (upperTuple (actualExpCartanLogPoint l))).det≠0:=
  isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_injective_iff_isUnit.mp (preconditioned_original_derivative_injective ny l R B c1 Q)))

theorem actual_original_handle_pressure_correction
    (k:ℕ)(τ:ℕ→ℂ)(Y:ℕ→Flavors)(l w:(N:ℕ)→CoeffPoint N)
    (B:(N:ℕ)→CoeffPoint N→L[ℂ]CoeffPoint N)
    (U:∀N a,‖Y N a‖=1)(ny:∀N a,Y N a≠0)
    (R:∀N,actualLogChartRegular (Y N) (l N))(W:∀N,actualLogChartRegular (Y N) (w N))
    (X:∀N,actualLogChartDistinct (l N))(X':∀N,actualLogChartDistinct (w N))
    {c:ℝ≥0}(c1:c<1)
    (Ql:∀N,‖ContinuousLinearMap.id ℂ (CoeffPoint N)-(B N).comp
      (fderiv ℂ (actualLogMultiplicativeResidual k (τ N) (Y N)) (l N))‖₊≤c)
    (Qw:∀N,‖ContinuousLinearMap.id ℂ (CoeffPoint N)-(B N).comp
      (fderiv ℂ (actualLogMultiplicativeResidual k (τ N) (Y N)) (w N))‖₊≤c)
    (h qC qW:ℕ→ℝ)(H:∀N,‖w N-l N‖≤h N)
    (qCh:∀N,qC N≤1/2)(qWh:∀N,qW N≤1/2)
    (QC:∀N,actualNormalizedChiralRelativeErrors (Y N) (l N) (w N) (qC N))
    (QL:∀N,actualVectorRelativeErrors (lowerTuple (actualExpCartanLogPoint (l N)))
      (lowerTuple (actualExpCartanLogPoint (w N))) (qW N))
    (QU:∀N,actualVectorRelativeErrors (upperTuple (actualExpCartanLogPoint (l N)))
      (upperTuple (actualExpCartanLogPoint (w N))) (qW N))
    (hLim:Tendsto (fun N:ℕ=>h N*Real.sqrt N) atTop (𝓝 0))
    (cLim:Tendsto (fun N:ℕ=>qC N*Real.sqrt N) atTop (𝓝 0))
    (wLim:Tendsto (fun N:ℕ=>qW N*Real.sqrt N) atTop (𝓝 0)):
    Tendsto (fun N:ℕ=>
      |Real.log ‖handleElement k (τ N) (Y N) (lowerTuple (actualExpCartanLogPoint (w N)))
        (upperTuple (actualExpCartanLogPoint (w N)))‖-
      Real.log ‖handleElement k (τ N) (Y N) (lowerTuple (actualExpCartanLogPoint (l N)))
        (upperTuple (actualExpCartanLogPoint (l N)))‖|/((N:ℝ)*Real.sqrt N)) atTop (𝓝 0):=by
  let J(N:ℕ):ℝ:=
      |Real.log ‖(originalJacobian k (τ N) (Y N) (lowerTuple (actualExpCartanLogPoint (w N)))
          (upperTuple (actualExpCartanLogPoint (w N)))).det‖-
        Real.log ‖(originalJacobian k (τ N) (Y N) (lowerTuple (actualExpCartanLogPoint (l N)))
          (upperTuple (actualExpCartanLogPoint (l N)))).det‖|
  have E:Tendsto (fun N:ℕ=>J N/((N:ℝ)*Real.sqrt N)) atTop (𝓝 0):=
    actual_preconditioned_original_determinant_pressure_correction k τ Y l w B ny R W c1 Ql Qw
  have Bnd:=(((E.const_mul 2).add (hLim.const_mul 4)).add (cLim.const_mul 6)).add (wLim.const_mul 6)
  simp only [mul_zero,add_zero] at Bnd
  apply squeeze_zero' (.of_forall (fun N=>div_nonneg (abs_nonneg _) (by positivity))) _ Bnd
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have n0:0<(N:ℝ):=by exact_mod_cast hN
  have s0:0<Real.sqrt N:=Real.sqrt_pos_of_pos n0
  have E₁:=actual_preconditioned_original_det_nonzero (ny N) (l N) (R N) (B N) c1 (Ql N)
  have E₂:=actual_preconditioned_original_det_nonzero (ny N) (w N) (W N) (B N) c1 (Qw N)
  have K:=actual_handle_log_modulus_correction_bound (U N) (ny N) (l N) (w N) (R N) (W N)
    (X N) (X' N) E₁ E₂ (H N) (qCh N) (qWh N) (QC N) (QL N) (QU N)
  change _≤2*(J N/((N:ℝ)*Real.sqrt N))+4*(h N*Real.sqrt N)+6*(qC N*Real.sqrt N)+6*(qW N*Real.sqrt N)
  calc
    _≤(2*J N+4*(N:ℝ)^2*h N+6*(N:ℝ)^2*qC N+6*(N:ℝ)^2*qW N)/((N:ℝ)*Real.sqrt N):=
      div_le_div_of_nonneg_right K (mul_pos n0 s0).le
    _=_:=by
      field_simp [n0.ne',s0.ne']
      rw [Real.sq_sqrt n0.le]
      ring
#print axioms actual_original_handle_pressure_correction
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
