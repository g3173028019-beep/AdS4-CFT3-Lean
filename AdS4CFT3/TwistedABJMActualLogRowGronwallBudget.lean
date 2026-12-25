import AdS4CFT3.TwistedABJMActualNonuniformDerivativeBudget
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
/-! # Improved actual row-change budget from its differential equation

Along the real straight logarithmic interpolation between two trial
points, the exact original row obeys P'_u(t)=P_u(t) Jlog_u(t)·δ.
The row log-Jacobian norm bound uses k+2∑m along that actual row.
Applying the resolved Gronwall inequality to the difference from its
center row gives
  |P_u(w)−P_u(l)| ≤ |P_u(l)| [exp(r(k+2∑m))-1].
This is valid without taking a branch of log(P_u), and keeps the
off-shell multiplier. Unlike the crude 4N product exponent, the
exponent here uses the actual oriented edge slopes, allowing radial
long-range cancellation to improve the budget.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Set Metric
variable {N k:ℕ}{τ:ℂ}{Y:Flavors}

def actualLogRealSegment(l w:CoeffPoint N)(t:ℝ):CoeffPoint N:=l+t•(w-l)

theorem actual_log_real_segment_derivative(l w:CoeffPoint N)(t:ℝ):
    HasDerivAt (actualLogRealSegment l w) (w-l) t:=by
  apply hasDerivAt_pi.mpr
  intro i
  change HasDerivAt (fun x:ℝ=>l i+x•(w i-l i)) (w i-l i) t
  simpa only [id_eq,one_smul] using ((hasDerivAt_id t).smul_const (w i-l i)).const_add (l i)

theorem actual_log_real_segment_in_ball(l w:CoeffPoint N){r:ℝ}(r0:0≤r)
    (W:w∈closedBall l r){t:ℝ}(T:t∈Icc 0 1):
    actualLogRealSegment l w t∈closedBall l r:=by
  have rad:‖w-l‖≤r:=by rw [←dist_eq_norm];exact W
  change dist (l+t•(w-l)) l≤r
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg T.1]
  exact (mul_le_mul_of_nonneg_left rad T.1).trans (by nlinarith [mul_nonneg r0 (sub_nonneg.mpr T.2)])

theorem actual_log_row_path_derivative(l w:CoeffPoint N)(t:ℝ)(u:CoeffIndex N)
    (H:actualLogChartRegular Y (actualLogRealSegment l w t))(ny:∀a,Y a≠0):
    HasDerivAt (fun s:ℝ=>trueRows k τ Y (actualExpCartanLogPoint (actualLogRealSegment l w s)) u)
      (trueRows k τ Y (actualExpCartanLogPoint (actualLogRealSegment l w t)) u*
        (originalLogJacobian (k:ℂ) Y
          (lowerTuple (actualExpCartanLogPoint (actualLogRealSegment l w t)))
          (upperTuple (actualExpCartanLogPoint (actualLogRealSegment l w t)))).mulVec (w-l) u) t:=by
  let p:=actualLogRealSegment l w
  let F:CoeffPoint N→CoeffPoint N:=actualLogMultiplicativeResidual k τ Y
  let proj:CoeffPoint N→L[ℝ]ℂ:=(ContinuousLinearMap.proj u:CoeffPoint N→L[ℂ]ℂ).restrictScalars ℝ
  have DF:HasFDerivAt F ((fderiv ℂ F (p t)).restrictScalars ℝ) (p t):=
    (actual_log_residual_regular_differentiable (p t) H).hasFDerivAt.restrictScalars ℝ
  have J:=DF.comp_hasDerivAt t (actual_log_real_segment_derivative l w t)
  have J':HasDerivAt (fun s=>F (p s) u) (fderiv ℂ F (p t) (w-l) u) t:=
    proj.hasFDerivAt.comp_hasDerivAt t J
  have D:=J'.add_const 1
  have D':HasDerivAt (fun s:ℝ=>trueRows k τ Y (actualExpCartanLogPoint (p s)) u)
      (fderiv ℂ F (p t) (w-l) u) t:=by
    convert D using 1
    funext x
    change _=trueRows k τ Y (actualExpCartanLogPoint (p x)) u-1+1
    ring
  apply D'.congr_deriv
  dsimp [F]
  rw [actual_log_multiplicative_residual_fderiv_apply ny (p t) (w-l) H,actual_original_offshell_action]

theorem gronwall_zero_start_relative_bound (K A:ℝ):
    gronwallBound 0 K (K*A) 1=A*(Real.exp K-1):=by
  by_cases H:K=0
  · simp [H,gronwallBound_K0]
  · rw [gronwallBound_of_K_ne_0 H]
    field_simp [H] <;> ring

theorem actual_log_row_nonuniform_gronwall_change(ny:∀a,Y a≠0)
    (l w:CoeffPoint N){r:ℝ}(r0:0≤r)(W:w∈closedBall l r)
    (R:∀y∈closedBall l r,actualLogChartRegular Y y)
    (m:Fin N→Fin N→ℝ)(M:∀y∈closedBall l r,∀i j,‖actualLogSlopeAt Y (actualExpCartanLogPoint y) i j‖≤m i j)
    (u:CoeffIndex N):
    ‖trueRows k τ Y (actualExpCartanLogPoint w) u-trueRows k τ Y (actualExpCartanLogPoint l) u‖≤
      ‖trueRows k τ Y (actualExpCartanLogPoint l) u‖*
        (Real.exp (((k:ℝ)+2*actualEdgeBudgetRowSum m u)*r)-1):=by
  let p:=actualLogRealSegment l w
  let row(y:CoeffPoint N):ℂ:=trueRows k τ Y (actualExpCartanLogPoint y) u
  let f(t:ℝ):ℂ:=row (p t)-row l
  let f'(t:ℝ):ℂ:=row (p t)*(originalLogJacobian (k:ℂ) Y
    (lowerTuple (actualExpCartanLogPoint (p t))) (upperTuple (actualExpCartanLogPoint (p t)))).mulVec (w-l) u
  let A:=‖row l‖
  let K:=((k:ℝ)+2*actualEdgeBudgetRowSum m u)*r
  have ml:∀i j,0≤m i j:=fun i j=>(norm_nonneg _).trans (M l (mem_closedBall_self r0) i j)
  have M0:=actual_edge_budget_row_nonneg m ml u
  have K0:0≤K:=by dsimp [K]; positivity
  have mem(t:ℝ)(ht:t∈Icc 0 1):p t∈closedBall l r:=actual_log_real_segment_in_ball l w r0 W ht
  have D(t:ℝ)(ht:t∈Icc 0 1):HasDerivAt f (f' t) t:=
    (actual_log_row_path_derivative l w t u (R _ (mem t ht)) ny).sub_const (row l)
  have FC:ContinuousOn f (Icc 0 1):=fun t ht=>(D t ht).continuousAt.continuousWithinAt
  have FD:∀t∈Ico (0:ℝ) 1,HasDerivWithinAt f (f' t) (Ici t) t:=
    fun t ht=>(D t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt
  have F0:‖f 0‖≤0:=by simp [f,p,actualLogRealSegment]
  have rad:‖w-l‖≤r:=by rw [←dist_eq_norm];exact W
  have B(t:ℝ)(ht:t∈Ico 0 1):‖f' t‖≤K*‖f t‖+K*A:=by
    have H:=actual_original_log_action_nonuniform_bound (k:=k) (actualExpCartanLogPoint (p t)) (w-l)
      m (M _ (mem t ⟨ht.1,ht.2.le⟩)) u
    have H':‖(originalLogJacobian (k:ℂ) Y
        (lowerTuple (actualExpCartanLogPoint (p t))) (upperTuple (actualExpCartanLogPoint (p t)))).mulVec (w-l) u‖≤K:=
      H.trans (mul_le_mul_of_nonneg_left rad (by positivity))
    have Q:‖row (p t)‖≤‖f t‖+A:=by
      simpa only [f,A,sub_add_cancel] using norm_add_le (row (p t)-row l) (row l)
    dsimp [f']
    rw [norm_mul]
    exact (mul_le_mul Q H' (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have G:=norm_le_gronwallBound_of_norm_deriv_right_le FC FD F0 B 1 (by norm_num)
  rw [sub_zero,gronwall_zero_start_relative_bound] at G
  have E:p 1=w:=by simp [p,actualLogRealSegment]
  change ‖row (p 1)-row l‖≤A*(Real.exp K-1) at G
  rw [E] at G
  exact G

#print axioms actual_log_row_path_derivative
#print axioms actual_log_row_nonuniform_gronwall_change
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
