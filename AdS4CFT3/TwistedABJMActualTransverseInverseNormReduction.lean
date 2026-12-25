import AdS4CFT3.TwistedABJMActualTransverseLogJacobianKernel
/-! # Quantitative original inverse action from transverse conditioning

For each actual positive-rank/level original log-Jacobian J,
decompose w=c·1+d·r+u, where c and d are lower and relative means,
r is lower zero/upper one, and u has both means zero. Relative
mean equation for Jw=b gives |d|≤2||b||/k exactly. Let μ bound
||center(Jr)||, α bound the lower mean of Jr, β bound the lower
mean of Ju per ||u|| in the transverse subspace, and A be a genuine
transverse inverse bound ||u||≤A||center(Ju)||. Then
 U=A(2+2μ/k),
 ||u||≤U||b||,
 |c|≤(1+2α/k+βU)||b||/k,
 so ||w||≤[U+2/k+(1+2α/k+βU)/k]||b||.
These are sufficient quantitative bounds in the original sup-log
coordinates, separating the known physical universal mean modes
from the real unresolved transverse control. No claim that A
is uniform in large N.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Matrix
variable {N k:ℕ}{Y:Flavors}

theorem actual_lower_mean_sup_bound(hN:0<N)(w:CoeffPoint N):
    ‖actualLowerLogMean w‖≤‖w‖:=by
  have n0:0<(N:ℝ):=by exact_mod_cast hN
  rw [actualLowerLogMean,norm_div,Complex.norm_natCast,div_le_iff₀ n0]
  calc
    _≤∑i:Fin N,‖w (.inl i)‖:=norm_sum_le _ _
    _≤∑_:Fin N,‖w‖:=sum_le_sum fun i _=>norm_le_pi_norm w (.inl i)
    _=_:=by simp;ring

theorem actual_upper_mean_sup_bound(hN:0<N)(w:CoeffPoint N):
    ‖actualUpperLogMean w‖≤‖w‖:=by
  have n0:0<(N:ℝ):=by exact_mod_cast hN
  rw [actualUpperLogMean,norm_div,Complex.norm_natCast,div_le_iff₀ n0]
  calc
    _≤∑j:Fin N,‖w (.inr j)‖:=norm_sum_le _ _
    _≤∑_:Fin N,‖w‖:=sum_le_sum fun j _=>norm_le_pi_norm w (.inr j)
    _=_:=by simp;ring

theorem actual_relative_mean_sup_bound(hN:0<N)(w:CoeffPoint N):
    ‖actualRelativeLogMean w‖≤2*‖w‖:=
  (norm_sub_le _ _).trans (by linarith [actual_lower_mean_sup_bound hN w,actual_upper_mean_sup_bound hN w])

theorem actual_centered_sup_bound(hN:0<N)(w:CoeffPoint N):
    ‖actualCenteredLogVector w‖≤2*‖w‖:=by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro u
  cases u with
  | inl i=>
    change ‖w (.inl i)-actualLowerLogMean w‖≤_
    exact (norm_sub_le _ _).trans (by linarith [norm_le_pi_norm w (.inl i),actual_lower_mean_sup_bound hN w])
  | inr j=>
    change ‖w (.inr j)-actualUpperLogMean w‖≤_
    exact (norm_sub_le _ _).trans (by linarith [norm_le_pi_norm w (.inr j),actual_upper_mean_sup_bound hN w])

theorem actual_common_vector_sup_bound(c:ℂ):‖actualCommonLogVector (N:=N) c‖≤‖c‖:=by
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun _=>le_rfl)

theorem actual_relative_vector_sup_bound(c:ℂ):‖actualRelativeLogVector (N:=N) c‖≤‖c‖:=by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro u
  cases u <;> simp [actualRelativeLogVector]

theorem actual_relative_log_vector_smul(c:ℂ):
    actualRelativeLogVector (N:=N) c=c•actualRelativeLogVector (N:=N) 1:=by
  funext u;cases u <;> simp [actualRelativeLogVector]

theorem actual_log_jacobian_action_smul(k:ℂ)(Y:Flavors)(z w:CoeffPoint N)(c:ℂ):
    actualLogJacobianAction k Y z (c•w)=c•actualLogJacobianAction k Y z w:=by
  exact Matrix.mulVec_smul _ _ _

theorem actual_centered_log_vector_smul(w:CoeffPoint N)(c:ℂ):
    actualCenteredLogVector (c•w)=c•actualCenteredLogVector w:=by
  have L:actualLowerLogMean (c•w)=c*actualLowerLogMean w:=by
    unfold actualLowerLogMean
    simp only [Pi.smul_apply,smul_eq_mul,←mul_sum];ring
  have U:actualUpperLogMean (c•w)=c*actualUpperLogMean w:=by
    unfold actualUpperLogMean
    simp only [Pi.smul_apply,smul_eq_mul,←mul_sum];ring
  funext u
  cases u with
  | inl i=>
    change c*w (.inl i)-actualLowerLogMean (c•w)=c*(w (.inl i)-actualLowerLogMean w)
    rw [L];ring
  | inr j=>
    change c*w (.inr j)-actualUpperLogMean (c•w)=c*(w (.inr j)-actualUpperLogMean w)
    rw [U];ring

theorem actual_lower_log_mean_add(w v:CoeffPoint N):
    actualLowerLogMean (w+v)=actualLowerLogMean w+actualLowerLogMean v:=by
  unfold actualLowerLogMean
  simp only [Pi.add_apply,sum_add_distrib,add_div]

theorem actual_lower_log_mean_smul(w:CoeffPoint N)(c:ℂ):
    actualLowerLogMean (c•w)=c*actualLowerLogMean w:=by
  unfold actualLowerLogMean
  simp only [Pi.smul_apply,smul_eq_mul,←mul_sum];ring

theorem actual_original_log_inverse_action_reduction(hN:0<N)(hk:0<k)
    (Y:Flavors)(z w b:CoeffPoint N)(Eq:actualLogJacobianAction k Y z w=b)
    {A μ α β:ℝ}(A0:0≤A)(μ0:0≤μ)(α0:0≤α)(β0:0≤β)
    (T:∀v,actualZeroNodeMeans v→‖v‖≤A*‖actualCenteredLogVector (actualLogJacobianAction k Y z v)‖)
    (M:‖actualCenteredLogVector (actualLogJacobianAction k Y z (actualRelativeLogVector 1))‖≤μ)
    (L:‖actualLowerLogMean (actualLogJacobianAction k Y z (actualRelativeLogVector 1))‖≤α)
    (P:∀v,actualZeroNodeMeans v→‖actualLowerLogMean (actualLogJacobianAction k Y z v)‖≤β*‖v‖):
    ‖w‖≤(A*(2+2*μ/k)+2/k+(1+2*α/k+β*A*(2+2*μ/k))/k)*‖b‖:=by
  let d:=actualRelativeLogMean w
  let c:=actualLowerLogMean w
  let u:=actualCenteredLogVector w
  let U:ℝ:=A*(2+2*μ/k)
  let J:=actualLogJacobianAction (k:ℂ) Y z
  have k0:0<(k:ℝ):=by exact_mod_cast hk
  have kn:(k:ℂ)≠0:=by exact_mod_cast hk.ne'
  have U0:0≤U:=by dsimp [U];positivity
  have E:=actual_log_jacobian_differential_mean_elimination hN hk Y z w b Eq
  have D':d=actualRelativeLogMean b/k:=E.1
  have D:‖d‖≤2/k*‖b‖:=by
    rw [D',norm_div,Complex.norm_natCast]
    exact (div_le_div_of_nonneg_right (actual_relative_mean_sup_bound hN b) k0.le).trans_eq (by ring)
  have Tu:actualCenteredLogVector (J u)=actualCenteredLogVector b-
      d•actualCenteredLogVector (J (actualRelativeLogVector 1)):=by
    rw [show d=actualRelativeLogMean b/k from E.1]
    rw [←actual_centered_log_vector_smul,←actual_log_jacobian_action_smul,←actual_relative_log_vector_smul]
    exact E.2
  have V:actualZeroNodeMeans u:=actual_centered_vector_zero_means hN w
  have Tbound:‖actualCenteredLogVector (J u)‖≤(2+2*μ/k)*‖b‖:=by
    rw [Tu]
    calc
      _≤‖actualCenteredLogVector b‖+‖d•actualCenteredLogVector (J (actualRelativeLogVector 1))‖:=norm_sub_le _ _
      _≤2*‖b‖+(2/k*‖b‖)*μ:=by
        rw [norm_smul]
        exact add_le_add (actual_centered_sup_bound hN b) (mul_le_mul D M (norm_nonneg _) (by positivity))
      _=_:=by ring
  have Ub:‖u‖≤U*‖b‖:=(T u V).trans ((mul_le_mul_of_nonneg_left Tbound A0).trans_eq (by dsimp [U];ring))
  have Cmean:actualLowerLogMean b=(k:ℂ)*c+d*actualLowerLogMean (J (actualRelativeLogVector 1))+
      actualLowerLogMean (J u):=by
    have W: b=J (actualCommonLogVector c)+J (actualRelativeLogVector d)+J u:=by
      rw [←Eq]
      change J w=_
      nth_rw 1 [actual_log_vector_mean_decomposition w]
      simp only [J,actual_log_jacobian_action_add]
      rfl
    rw [W,actual_lower_log_mean_add,actual_lower_log_mean_add]
    rw [show J (actualCommonLogVector c)=actualCommonLogVector ((k:ℂ)*c) from actual_log_jacobian_common_mode k Y z c]
    rw [actual_common_lower_mean hN,actual_relative_log_vector_smul,
      show J (d•actualRelativeLogVector 1)=d•J (actualRelativeLogVector 1) from actual_log_jacobian_action_smul k Y z _ d,
      actual_lower_log_mean_smul]
  have Ceq:(k:ℂ)*c=actualLowerLogMean b-d*actualLowerLogMean (J (actualRelativeLogVector 1))-
      actualLowerLogMean (J u):=by linear_combination -Cmean
  have CB0:‖(k:ℂ)*c‖≤(1+2*α/k+β*U)*‖b‖:=by
    rw [Ceq]
    calc
      _≤‖actualLowerLogMean b-d*actualLowerLogMean (J (actualRelativeLogVector 1))‖+
        ‖actualLowerLogMean (J u)‖:=norm_sub_le _ _
      _≤(‖actualLowerLogMean b‖+‖d‖*‖actualLowerLogMean (J (actualRelativeLogVector 1))‖)+
        ‖actualLowerLogMean (J u)‖:=by
          rw [←norm_mul]
          exact add_le_add_left (norm_sub_le _ _) _
      _≤(‖b‖+(2/k*‖b‖)*α)+β*(U*‖b‖):=
        add_le_add (add_le_add (actual_lower_mean_sup_bound hN b) (mul_le_mul D L (norm_nonneg _) (by positivity)))
          ((P u V).trans (mul_le_mul_of_nonneg_left Ub β0))
      _=_:=by ring
  have CB: (k:ℝ)*‖c‖≤(1+2*α/k+β*U)*‖b‖:=by
    simpa only [norm_mul,Complex.norm_natCast] using CB0
  have Cb:‖c‖≤((1+2*α/k+β*U)/k)*‖b‖:=by
    rw [div_mul_eq_mul_div,le_div_iff₀ k0]
    simpa only [mul_comm] using CB
  have Z:w=actualCommonLogVector c+actualRelativeLogVector d+u:=actual_log_vector_mean_decomposition w
  calc
    _≤‖actualCommonLogVector c+actualRelativeLogVector d‖+‖u‖:=by nth_rw 1 [Z];exact norm_add_le _ _
    _≤(‖c‖+‖d‖)+‖u‖:=add_le_add_left ((norm_add_le _ _).trans
      (add_le_add (actual_common_vector_sup_bound c) (actual_relative_vector_sup_bound d))) _
    _≤(((1+2*α/k+β*U)/k)*‖b‖+2/k*‖b‖)+U*‖b‖:=add_le_add (add_le_add Cb D) Ub
    _=_:=by dsimp [U];ring

#print axioms actual_original_log_inverse_action_reduction
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
