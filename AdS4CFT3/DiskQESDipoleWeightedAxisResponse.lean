import AdS4CFT3.DiskQESDipoleGeneratedWeights

/-!
# True noncompact dipole Green response at the physical axis

For the exceptional branch the ratio rim/axis is exactly the
reduction-of-order seed, strictly increasing. Thus the singular
companion multiplying the integrable tail is controlled after
division by the regular square root, just as the exact Green
comparison requires. The singular companion current-to-height
ratio tends to one, so both the true response and its radial
current have finite normalized coefficients at the actual axis.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Dipole

theorem dipole_seed_strict_mono : StrictMonoOn seed (Ioo 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
  · intro x T;exact (seed_derivative ⟨T.1.le,T.2⟩).continuousAt.continuousWithinAt
  · intro x T;rw [interior_Ioo] at T
    rw [(seed_derivative ⟨T.1.le,T.2⟩).deriv]
    unfold seedSlope
    exact div_pos (sq_pos_of_pos T.1) (sq_pos_of_pos (gap_positive ⟨T.1.le,T.2⟩))

theorem dipole_seed_positive {t : ℝ} (T : t∈Ioo (0:ℝ) 1):0<seed t := by
  have M:StrictMonoOn seed (Ico 0 1):=by
    apply strictMonoOn_of_deriv_pos (convex_Ico 0 1)
    · intro x X;exact (seed_derivative X).continuousAt.continuousWithinAt
    · intro x X;rw [interior_Ico] at X
      rw [(seed_derivative ⟨X.1.le,X.2⟩).deriv]
      unfold seedSlope
      exact div_pos (sq_pos_of_pos X.1) (sq_pos_of_pos (gap_positive ⟨X.1.le,X.2⟩))
  have H:=M (show (0:ℝ)∈Ico 0 1 by norm_num) ⟨T.1.le,T.2⟩ T.1
  simpa [seed] using H

theorem dipole_rim_positive {t : ℝ} (T : t∈Ioo (0:ℝ) 1):0<rimMode t:=
  mul_pos (axis_positive ⟨T.1.le,T.2⟩) (dipole_seed_positive T)

theorem dipole_branch_order {t s : ℝ} (T : t∈Ioo (0:ℝ) 1) (S : s∈Ioo (0:ℝ) 1) (H:t≤s):
    rimMode t*axisMode s≤axisMode t*rimMode s := by
  have A:=dipole_seed_strict_mono.monotoneOn T S H
  have B:=mul_le_mul_of_nonneg_left A (mul_nonneg (axis_positive ⟨T.1.le,T.2⟩).le
    (axis_positive ⟨S.1.le,S.2⟩).le)
  unfold rimMode
  nlinarith only [B]

theorem dipole_weighted_coeff_cont {j : ℝ→ℝ} (S : EndpointDipoleSource j):
    ContinuousOn (fromRim j) (Icc 0 1) ∧ ContinuousOn (toAxis j) (Icc 0 1) := by
  obtain ⟨A,B⟩:=endpoint_dipole_full_integrable S
  exact ⟨Angular.full_primitive_cont A,Angular.full_tail_cont B⟩

theorem dipole_weighted_axis_tail_bound {j : ℝ→ℝ} (S : EndpointDipoleSource j)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    ‖rimMode t*toAxis j t/axisMode t‖≤∫x in t..1,‖rimMode x*j x‖ := by
  have A:=dipole_rim_positive T
  have Upos:=axis_positive ⟨T.1.le,T.2⟩
  have I:IntervalIntegrable (fun x=>‖axisMode x*j x‖) volume t 1:=((endpoint_dipole_split S).axisIntegral t T).norm
  have J:IntervalIntegrable (fun x=>‖rimMode x*j x‖) volume t 1:=by
    apply (endpoint_dipole_full_integrable S).1.norm.mono_set
    rw [uIcc_of_le T.2.le,uIcc_of_le zero_le_one];exact Icc_subset_Icc T.1.le le_rfl
  have K:=intervalIntegral.integral_mono_on_of_le_Ioo T.2.le (I.const_mul (rimMode t)) (J.const_mul (axisMode t))
    (fun x X=>by
      have V:x∈Ioo (0:ℝ) 1:=⟨T.1.trans X.1,X.2⟩
      rw [norm_mul,norm_mul,Real.norm_of_nonneg (axis_positive ⟨V.1.le,V.2⟩).le,
        Real.norm_of_nonneg (dipole_rim_positive V).le]
      have W:=mul_le_mul_of_nonneg_right (dipole_branch_order T V X.1.le) (norm_nonneg (j x))
      nlinarith only [W])
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at K
  rw [norm_div,norm_mul,Real.norm_of_nonneg A.le,Real.norm_of_nonneg Upos.le]
  apply (div_le_iff₀ Upos).mpr
  calc
    rimMode t*‖toAxis j t‖≤rimMode t*(∫x in t..1,‖axisMode x*j x‖):=
      mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm T.2.le) A.le
    _≤axisMode t*(∫x in t..1,‖rimMode x*j x‖):=K
    _=_:=mul_comm _ _

theorem dipole_weighted_axis_tail_zero {j : ℝ→ℝ} (S : EndpointDipoleSource j):
    Tendsto (fun t=>rimMode t*toAxis j t/axisMode t) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have H:=Angular.endpoint_closed_axis_limit (Angular.full_tail_cont (endpoint_dipole_full_integrable S).1.norm)
  have L:Tendsto (fun t=>∫x in t..(1:ℝ),‖rimMode x*j x‖) (𝓝[<] (1:ℝ)) (𝓝 0):=by simpa using H
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ L
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t T
  exact dipole_weighted_axis_tail_bound S T

theorem dipole_weighted_axis_height_scaled {j : ℝ→ℝ} (S : EndpointDipoleSource j):
    Tendsto (fun t=>response j t/axisMode t) (𝓝[<] (1:ℝ)) (𝓝 (-fromRim j 1)) := by
  have H:=((Angular.endpoint_closed_axis_limit (dipole_weighted_coeff_cont S).1).neg.sub (dipole_weighted_axis_tail_zero S))
  rw [sub_zero] at H
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t T
  unfold response
  field_simp [(axis_positive ⟨T.1.le,T.2⟩).ne'] <;>ring

theorem dipole_rim_flux_ratio {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    rimFlux t/rimMode t= -1/t+1/(rimMode t*axisMode t) := by
  have V:=axis_positive ⟨T.1.le,T.2⟩
  have E:=dipole_seed_positive T
  unfold rimFlux rimMode axisFlux
  field_simp [V.ne',E.ne',T.1.ne'] <;>ring

theorem dipole_rim_flux_ratio_axis :
    Tendsto (fun t=>rimFlux t/rimMode t) (𝓝[<] (1:ℝ)) (𝓝 1) := by
  have X:Tendsto (fun t:ℝ=>t) (𝓝[<] (1:ℝ)) (𝓝 1):=tendsto_id.mono_left nhdsWithin_le_nhds
  have M:Tendsto (fun _ :ℝ=>(-1:ℝ)) (𝓝[<] (1:ℝ)) (𝓝 (-1)):=tendsto_const_nhds
  have P:Tendsto (fun _ :ℝ=>(1:ℝ)) (𝓝[<] (1:ℝ)) (𝓝 1):=tendsto_const_nhds
  have A:=M.div X one_ne_zero
  have B:=P.div dipole_rim_axis_product_limit (by norm_num)
  have H:=A.add B;norm_num at H
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t T
  simpa [one_div,mul_inv_rev] using (dipole_rim_flux_ratio T).symm

theorem dipole_axis_flux_scaled :
    Tendsto (fun t=>axisFlux t/axisMode t) (𝓝[<] (1:ℝ)) (𝓝 (-1)) := by
  have X:Tendsto (fun t:ℝ=>t) (𝓝[<] (1:ℝ)) (𝓝 1):=tendsto_id.mono_left nhdsWithin_le_nhds
  have M:Tendsto (fun _ :ℝ=>(-1:ℝ)) (𝓝[<] (1:ℝ)) (𝓝 (-1)):=tendsto_const_nhds
  have H:=M.div X one_ne_zero
  rw [div_one] at H
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t T
  have V:=axis_positive ⟨T.1.le,T.2⟩
  apply (eq_div_iff V.ne').mpr;change (-1:ℝ)/t*axisMode t=axisFlux t;unfold axisFlux;ring

theorem dipole_weighted_axis_flux_scaled {j : ℝ→ℝ} (S : EndpointDipoleSource j):
    Tendsto (fun t=>responseFlux j t/axisMode t) (𝓝[<] (1:ℝ)) (𝓝 (fromRim j 1)) := by
  have A:=dipole_rim_flux_ratio_axis.mul (dipole_weighted_axis_tail_zero S);rw [mul_zero] at A
  have B:=(dipole_axis_flux_scaled.neg.mul (Angular.endpoint_closed_axis_limit (dipole_weighted_coeff_cont S).1))
  norm_num at B
  have H:=B.sub A;rw [sub_zero] at H
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t T
  unfold responseFlux
  field_simp [(dipole_rim_positive T).ne',(axis_positive ⟨T.1.le,T.2⟩).ne'] <;>ring

#print axioms dipole_weighted_axis_height_scaled
#print axioms dipole_weighted_axis_flux_scaled
end AdS4CFT3.DiskQES.Dipole
