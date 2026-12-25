import AdS4CFT3.TwistedABJMActualQuantitativeLogRootCertificate
/-! # Microscopic derivative perturbation budgets before solving

Write each actual original log-Jacobian row as its Chern-Simons diagonal
term plus N genuine tangent-edge factors times relative log velocities.
On the supremum norm the row norm is bounded by k+2NM if the slopes
are bounded by M. The difference of two such log-Jacobian rows is
bounded by 2Nδ when each actual slope changes by at most δ. Restoring
the off-shell row factors gives the actual derivative change bound
E(k+2NM)+2NRδ, where E controls the change of actual multiplicative
rows and R bounds the center rows. No on-shell approximation, fixed
root pairing or uniform large-N assumption enters.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Matrix Complex
variable {N k:ℕ}{τ:ℂ}{Y:Flavors}

def actualLogSlopeAt(Y:Flavors)(z:CoeffPoint N)(i j:Fin N):ℂ:=
  tangentEdge Y (z (.inr j)/z (.inl i))

theorem actual_relative_log_velocity_bound(w:CoeffPoint N)(i j:Fin N):
    ‖w (.inr j)-w (.inl i)‖≤2*‖w‖:=by
  have L:=norm_le_pi_norm w (.inl i)
  have U:=norm_le_pi_norm w (.inr j)
  exact (norm_sub_le _ _).trans (by linarith)

theorem actual_original_log_action_norm_bound(z w:CoeffPoint N){M:ℝ}(M0:0≤M)
    (A:∀i j,‖actualLogSlopeAt Y z i j‖≤M)(u:CoeffIndex N):
    ‖(originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z)).mulVec w u‖≤
      ((k:ℝ)+2*(N:ℝ)*M)*‖w‖:=by
  have diag(v:CoeffIndex N):‖(k:ℂ)*w v‖≤(k:ℝ)*‖w‖:=by
    rw [norm_mul,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm w v) (by positivity)
  have edge(i j:Fin N):
      ‖actualLogSlopeAt Y z i j*(w (.inr j)-w (.inl i))‖≤2*M*‖w‖:=by
    rw [norm_mul]
    exact (mul_le_mul (A i j) (actual_relative_log_velocity_bound w i j)
      (norm_nonneg _) M0).trans_eq (by ring)
  cases u with
  | inl i =>
    rw [original_lower_log_action]
    change ‖(k:ℂ)*w (.inl i)+∑j:Fin N,actualLogSlopeAt Y z i j*(w (.inr j)-w (.inl i))‖≤_
    calc
      _≤‖(k:ℂ)*w (.inl i)‖+∑j:Fin N,‖actualLogSlopeAt Y z i j*(w (.inr j)-w (.inl i))‖:=
        (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
      _≤(k:ℝ)*‖w‖+∑_:Fin N,2*M*‖w‖:=add_le_add (diag _) (sum_le_sum fun j _=>edge i j)
      _=_:=by simp;ring
  | inr j =>
    rw [original_upper_log_action]
    change ‖(k:ℂ)*w (.inr j)+∑i:Fin N,actualLogSlopeAt Y z i j*(w (.inr j)-w (.inl i))‖≤_
    calc
      _≤‖(k:ℂ)*w (.inr j)‖+∑i:Fin N,‖actualLogSlopeAt Y z i j*(w (.inr j)-w (.inl i))‖:=
        (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
      _≤(k:ℝ)*‖w‖+∑_:Fin N,2*M*‖w‖:=add_le_add (diag _) (sum_le_sum fun i _=>edge i j)
      _=_:=by simp;ring

theorem actual_original_log_action_difference_bound(z z' w:CoeffPoint N){δ:ℝ}(δ0:0≤δ)
    (A:∀i j,‖actualLogSlopeAt Y z i j-actualLogSlopeAt Y z' i j‖≤δ)(u:CoeffIndex N):
    ‖(originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z)).mulVec w u-
      (originalLogJacobian (k:ℂ) Y (lowerTuple z') (upperTuple z')).mulVec w u‖≤
      2*(N:ℝ)*δ*‖w‖:=by
  have edge(i j:Fin N):
      ‖(actualLogSlopeAt Y z i j-actualLogSlopeAt Y z' i j)*(w (.inr j)-w (.inl i))‖≤2*δ*‖w‖:=by
    rw [norm_mul]
    exact (mul_le_mul (A i j) (actual_relative_log_velocity_bound w i j)
      (norm_nonneg _) δ0).trans_eq (by ring)
  cases u with
  | inl i =>
    rw [original_lower_log_action,original_lower_log_action]
    change ‖((k:ℂ)*w (.inl i)+∑j:Fin N,actualLogSlopeAt Y z i j*(w (.inr j)-w (.inl i)))-
      ((k:ℂ)*w (.inl i)+∑j:Fin N,actualLogSlopeAt Y z' i j*(w (.inr j)-w (.inl i)))‖≤_
    rw [add_sub_add_left_eq_sub,←sum_sub_distrib]
    simp_rw [←sub_mul]
    calc
      _≤∑j:Fin N,‖(actualLogSlopeAt Y z i j-actualLogSlopeAt Y z' i j)*(w (.inr j)-w (.inl i))‖:=norm_sum_le _ _
      _≤∑_:Fin N,2*δ*‖w‖:=sum_le_sum fun j _=>edge i j
      _=_:=by simp;ring
  | inr j =>
    rw [original_upper_log_action,original_upper_log_action]
    change ‖((k:ℂ)*w (.inr j)+∑i:Fin N,actualLogSlopeAt Y z i j*(w (.inr j)-w (.inl i)))-
      ((k:ℂ)*w (.inr j)+∑i:Fin N,actualLogSlopeAt Y z' i j*(w (.inr j)-w (.inl i)))‖≤_
    rw [add_sub_add_left_eq_sub,←sum_sub_distrib]
    simp_rw [←sub_mul]
    calc
      _≤∑i:Fin N,‖(actualLogSlopeAt Y z i j-actualLogSlopeAt Y z' i j)*(w (.inr j)-w (.inl i))‖:=norm_sum_le _ _
      _≤∑_:Fin N,2*δ*‖w‖:=sum_le_sum fun i _=>edge i j
      _=_:=by simp;ring

theorem actual_original_offshell_action(z w:CoeffPoint N)(u:CoeffIndex N):
    (originalJacobian k τ Y (lowerTuple z) (upperTuple z)).mulVec w u=
      trueRows k τ Y z u*((originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z)).mulVec w u):=by
  rw [originalJacobian,←Matrix.mulVec_mulVec]
  letI : DecidableEq (Fin N) := Classical.decEq _
  rw [Matrix.mulVec_diagonal]
  cases u <;> rfl

theorem actual_log_residual_derivative_difference_budget (ny:∀a,Y a≠0)
    (l l':CoeffPoint N)(H:actualLogChartRegular Y l)(H':actualLogChartRegular Y l')
    {M δ E R:ℝ}(M0:0≤M)(δ0:0≤δ)(E0:0≤E)(R0:0≤R)
    (S:∀i j,‖actualLogSlopeAt Y (actualExpCartanLogPoint l) i j‖≤M)
    (D:∀i j,‖actualLogSlopeAt Y (actualExpCartanLogPoint l) i j-
      actualLogSlopeAt Y (actualExpCartanLogPoint l') i j‖≤δ)
    (row:∀u,‖trueRows k τ Y (actualExpCartanLogPoint l') u‖≤R)
    (rowD:∀u,‖trueRows k τ Y (actualExpCartanLogPoint l) u-
      trueRows k τ Y (actualExpCartanLogPoint l') u‖≤E):
    ‖fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l-
      fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l'‖≤
      E*((k:ℝ)+2*(N:ℝ)*M)+2*(N:ℝ)*R*δ:=by
  let z:=actualExpCartanLogPoint l
  let z':=actualExpCartanLogPoint l'
  let C:ℝ:=E*((k:ℝ)+2*(N:ℝ)*M)+2*(N:ℝ)*R*δ
  have C0:0≤C:=by dsimp [C]; positivity
  apply ContinuousLinearMap.opNorm_le_bound _ C0
  intro w
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg C0 (norm_nonneg w))).2
  intro u
  change ‖fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l w u-
    fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l' w u‖≤C*‖w‖
  rw [actual_log_multiplicative_residual_fderiv_apply ny l w H,
    actual_log_multiplicative_residual_fderiv_apply ny l' w H',
    actual_original_offshell_action,actual_original_offshell_action]
  let a:=trueRows k τ Y z u
  let b:=trueRows k τ Y z' u
  let v:=(originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z)).mulVec w u
  let q:=(originalLogJacobian (k:ℂ) Y (lowerTuple z') (upperTuple z')).mulVec w u
  change ‖a*v-b*q‖≤C*‖w‖
  rw [show a*v-b*q=(a-b)*v+b*(v-q) by ring]
  have V:=actual_original_log_action_norm_bound (k:=k) z w M0 S u
  have Dv:=actual_original_log_action_difference_bound (k:=k) z z' w δ0 D u
  calc
    _≤‖a-b‖*‖v‖+‖b‖*‖v-q‖:=by simpa only [norm_mul] using norm_add_le ((a-b)*v) (b*(v-q))
    _≤E*(((k:ℝ)+2*(N:ℝ)*M)*‖w‖)+R*(2*(N:ℝ)*δ*‖w‖):=
      add_le_add (mul_le_mul (rowD u) V (norm_nonneg _) E0)
        (mul_le_mul (row u) Dv (norm_nonneg _) R0)
    _=_:=by dsimp [C];ring

#print axioms actual_log_residual_derivative_difference_budget
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
