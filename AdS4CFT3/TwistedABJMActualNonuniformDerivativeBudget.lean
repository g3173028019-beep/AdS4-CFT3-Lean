import AdS4CFT3.TwistedABJMActualFiniteCandidateCertificate
/-! # Original off-shell derivative norm via row-dependent edge budgets

The physically useful norm at large rank is not N times the worst
microscopic edge. Sum the actual edge magnitudes within each
original lower/upper row instead. For trial slope bounds mᵢⱼ and
slope change bounds eᵢⱼ, the row-dependent log-Jacobian action norm
is k+2∑m and its difference ≤2∑e. Restoring actual off-shell row
multipliers gives
  max_u {E_u(k+2 S_u)+2 A_u D_u}
for row error E_u, center row magnitude A_u, actual edge norm
sum S_u and actual edge difference sum D_u. This is the direct
original Fréchet derivative, so radial far tails can be treated
without paying N times a single near-divisor peak.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Complex Matrix
variable {N k:ℕ}{τ:ℂ}{Y:Flavors}

def actualEdgeBudgetRowSum(m:Fin N→Fin N→ℝ):CoeffIndex N→ℝ:=
  Sum.elim (fun i=>∑j:Fin N,m i j) (fun j=>∑i:Fin N,m i j)

theorem actual_edge_budget_row_nonneg(m:Fin N→Fin N→ℝ)(H:∀i j,0≤m i j)(u:CoeffIndex N):
    0≤actualEdgeBudgetRowSum m u:=by
  cases u with
  | inl i=>
    change 0≤∑j:Fin N,m i j
    exact sum_nonneg (fun j _=>H i j)
  | inr j=>
    change 0≤∑i:Fin N,m i j
    exact sum_nonneg (fun i _=>H i j)

theorem actual_original_log_action_nonuniform_bound(z w:CoeffPoint N)
    (m:Fin N→Fin N→ℝ)(M:∀i j,‖actualLogSlopeAt Y z i j‖≤m i j)(u:CoeffIndex N):
    ‖(originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z)).mulVec w u‖≤
      ((k:ℝ)+2*actualEdgeBudgetRowSum m u)*‖w‖:=by
  have G(i j):0≤m i j:=(norm_nonneg _).trans (M i j)
  have diag(v:CoeffIndex N):‖(k:ℂ)*w v‖≤(k:ℝ)*‖w‖:=by
    rw [norm_mul,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm w v) (by positivity)
  have edge(i j:Fin N):
      ‖actualLogSlopeAt Y z i j*(w (.inr j)-w (.inl i))‖≤2*m i j*‖w‖:=by
    rw [norm_mul]
    exact (mul_le_mul (M i j) (actual_relative_log_velocity_bound w i j)
      (norm_nonneg _) (G i j)).trans_eq (by ring)
  cases u with
  | inl i =>
    rw [original_lower_log_action]
    change ‖(k:ℂ)*w (.inl i)+∑j:Fin N,actualLogSlopeAt Y z i j*(w (.inr j)-w (.inl i))‖≤_
    calc
      _≤‖(k:ℂ)*w (.inl i)‖+∑j:Fin N,‖actualLogSlopeAt Y z i j*(w (.inr j)-w (.inl i))‖:=
        (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
      _≤(k:ℝ)*‖w‖+∑j:Fin N,2*m i j*‖w‖:=add_le_add (diag _) (sum_le_sum fun j _=>edge i j)
      _=_:=by
        change _=((k:ℝ)+2*(∑j:Fin N,m i j))*‖w‖
        rw [←sum_mul,←mul_sum];ring
  | inr j =>
    rw [original_upper_log_action]
    change ‖(k:ℂ)*w (.inr j)+∑i:Fin N,actualLogSlopeAt Y z i j*(w (.inr j)-w (.inl i))‖≤_
    calc
      _≤‖(k:ℂ)*w (.inr j)‖+∑i:Fin N,‖actualLogSlopeAt Y z i j*(w (.inr j)-w (.inl i))‖:=
        (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
      _≤(k:ℝ)*‖w‖+∑i:Fin N,2*m i j*‖w‖:=add_le_add (diag _) (sum_le_sum fun i _=>edge i j)
      _=_:=by
        change _=((k:ℝ)+2*(∑i:Fin N,m i j))*‖w‖
        rw [←sum_mul,←mul_sum];ring

theorem actual_original_log_action_nonuniform_difference_bound(z z' w:CoeffPoint N)
    (e:Fin N→Fin N→ℝ)(E:∀i j,‖actualLogSlopeAt Y z i j-actualLogSlopeAt Y z' i j‖≤e i j)
    (u:CoeffIndex N):
    ‖(originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z)).mulVec w u-
      (originalLogJacobian (k:ℂ) Y (lowerTuple z') (upperTuple z')).mulVec w u‖≤
      2*actualEdgeBudgetRowSum e u*‖w‖:=by
  have G(i j):0≤e i j:=(norm_nonneg _).trans (E i j)
  have edge(i j:Fin N):
      ‖(actualLogSlopeAt Y z i j-actualLogSlopeAt Y z' i j)*(w (.inr j)-w (.inl i))‖≤2*e i j*‖w‖:=by
    rw [norm_mul]
    exact (mul_le_mul (E i j) (actual_relative_log_velocity_bound w i j)
      (norm_nonneg _) (G i j)).trans_eq (by ring)
  cases u with
  | inl i =>
    rw [original_lower_log_action,original_lower_log_action]
    change ‖((k:ℂ)*w (.inl i)+∑j:Fin N,actualLogSlopeAt Y z i j*(w (.inr j)-w (.inl i)))-
      ((k:ℂ)*w (.inl i)+∑j:Fin N,actualLogSlopeAt Y z' i j*(w (.inr j)-w (.inl i)))‖≤_
    rw [add_sub_add_left_eq_sub,←sum_sub_distrib]
    simp_rw [←sub_mul]
    calc
      _≤∑j:Fin N,‖(actualLogSlopeAt Y z i j-actualLogSlopeAt Y z' i j)*(w (.inr j)-w (.inl i))‖:=norm_sum_le _ _
      _≤∑j:Fin N,2*e i j*‖w‖:=sum_le_sum fun j _=>edge i j
      _=_:=by
        change _=2*(∑j:Fin N,e i j)*‖w‖
        rw [←sum_mul,←mul_sum]
  | inr j =>
    rw [original_upper_log_action,original_upper_log_action]
    change ‖((k:ℂ)*w (.inr j)+∑i:Fin N,actualLogSlopeAt Y z i j*(w (.inr j)-w (.inl i)))-
      ((k:ℂ)*w (.inr j)+∑i:Fin N,actualLogSlopeAt Y z' i j*(w (.inr j)-w (.inl i)))‖≤_
    rw [add_sub_add_left_eq_sub,←sum_sub_distrib]
    simp_rw [←sub_mul]
    calc
      _≤∑i:Fin N,‖(actualLogSlopeAt Y z i j-actualLogSlopeAt Y z' i j)*(w (.inr j)-w (.inl i))‖:=norm_sum_le _ _
      _≤∑i:Fin N,2*e i j*‖w‖:=sum_le_sum fun i _=>edge i j
      _=_:=by
        change _=2*(∑i:Fin N,e i j)*‖w‖
        rw [←sum_mul,←mul_sum]

theorem actual_log_derivative_nonuniform_budget (ny:∀a,Y a≠0)
    (l l':CoeffPoint N)(H:actualLogChartRegular Y l)(H':actualLogChartRegular Y l')
    (m e:Fin N→Fin N→ℝ)(A E:CoeffIndex N→ℝ)
    (S:∀i j,‖actualLogSlopeAt Y (actualExpCartanLogPoint l) i j‖≤m i j)
    (D:∀i j,‖actualLogSlopeAt Y (actualExpCartanLogPoint l) i j-
      actualLogSlopeAt Y (actualExpCartanLogPoint l') i j‖≤e i j)
    (row:∀u,‖trueRows k τ Y (actualExpCartanLogPoint l') u‖≤A u)
    (rowD:∀u,‖trueRows k τ Y (actualExpCartanLogPoint l) u-
      trueRows k τ Y (actualExpCartanLogPoint l') u‖≤E u)
    {K:ℝ}(K0:0≤K)
    (budget:∀u,E u*((k:ℝ)+2*actualEdgeBudgetRowSum m u)+2*A u*actualEdgeBudgetRowSum e u≤K):
    ‖fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l-
      fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l'‖≤K:=by
  let z:=actualExpCartanLogPoint l
  let z':=actualExpCartanLogPoint l'
  apply ContinuousLinearMap.opNorm_le_bound _ K0
  intro w
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg K0 (norm_nonneg w))).2
  intro u
  change ‖fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l w u-
    fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l' w u‖≤K*‖w‖
  rw [actual_log_multiplicative_residual_fderiv_apply ny l w H,
    actual_log_multiplicative_residual_fderiv_apply ny l' w H',
    actual_original_offshell_action,actual_original_offshell_action]
  let a:=trueRows k τ Y z u
  let b:=trueRows k τ Y z' u
  let v:=(originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z)).mulVec w u
  let q:=(originalLogJacobian (k:ℂ) Y (lowerTuple z') (upperTuple z')).mulVec w u
  change ‖a*v-b*q‖≤K*‖w‖
  rw [show a*v-b*q=(a-b)*v+b*(v-q) by ring]
  have V:=actual_original_log_action_nonuniform_bound (k:=k) z w m S u
  have DE:=actual_original_log_action_nonuniform_difference_bound (k:=k) z z' w e D u
  have E0:0≤E u:=(norm_nonneg _).trans (rowD u)
  have A0:0≤A u:=(norm_nonneg _).trans (row u)
  calc
    _≤‖a-b‖*‖v‖+‖b‖*‖v-q‖:=by simpa only [norm_mul] using norm_add_le ((a-b)*v) (b*(v-q))
    _≤E u*(((k:ℝ)+2*actualEdgeBudgetRowSum m u)*‖w‖)+
      A u*(2*actualEdgeBudgetRowSum e u*‖w‖):=
      add_le_add (mul_le_mul (rowD u) V (norm_nonneg _) E0)
        (mul_le_mul (row u) DE (norm_nonneg _) A0)
    _=(E u*((k:ℝ)+2*actualEdgeBudgetRowSum m u)+2*A u*actualEdgeBudgetRowSum e u)*‖w‖:=by ring
    _≤_:=mul_le_mul_of_nonneg_right (budget u) (norm_nonneg _)

#print axioms actual_log_derivative_nonuniform_budget
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
