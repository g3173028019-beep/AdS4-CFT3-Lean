import AdS4CFT3.EdgeVirialSecond
/-! # Cancellation in the one-particle edge susceptibility
The logistic occupation differs from its step by an odd integrable
boundary layer. This controls the order T⁻¹ term, not just its limit. -/
noncomputable section
namespace AdS4CFT3.MassGas.Edge.Virial
open AdS4CFT3.MassGas Oscillatory QuantumGas MeasureTheory Real Set Filter
open scoped Topology
def step (y:ℝ):ℝ:=(Ioi (0:ℝ)).indicator (fun _=>1) y
def gap(y:ℝ):=sigmoid (2*y)-step y
lemma gap_meas:Measurable gap:=((continuous_sigmoid.comp (continuous_const.mul continuous_id)).measurable.sub (measurable_const.indicator measurableSet_Ioi))
lemma sig_exp (x:ℝ):sigmoid x≤exp x:=by
  have H:=sigmoid_mul_rexp_neg (-x)
  rw [neg_neg] at H
  exact H ▸ mul_le_of_le_one_left (exp_pos x).le (sigmoid_lt_one _).le
lemma gap_bound (y:ℝ):|gap y|≤exp (-2*|y|):=by
  by_cases h:0<y
  · rw [gap,step,indicator_of_mem (show y∈Ioi (0:ℝ) from h) _,abs_of_neg (sub_neg.mpr (sigmoid_lt_one _)),neg_sub,←sigmoid_neg,abs_of_pos h,←neg_mul]
    exact sig_exp _
  · rw [gap,step,indicator_of_notMem (show y∉Ioi 0 from h) _,sub_zero,abs_of_pos (sigmoid_pos _),abs_of_nonpos (le_of_not_gt h),mul_neg,neg_mul,neg_neg]
    exact sig_exp _
lemma gap_odd {y:ℝ} (hy:y≠0):gap (-y)= -gap y:=by
  rcases lt_or_gt_of_ne hy with h|h
  · simp [gap,step,Ioi,show 0< -y by linarith,h.not_gt,mul_neg,sigmoid_neg] <;> ring
  · simp [gap,step,Ioi,show ¬0< -y by linarith,h,mul_neg,sigmoid_neg] <;> ring
lemma gap_zero:(∫u:ℝ,gap u)=0:=by
  have h:=integral_neg_eq_self gap volume
  have hi:(∫u:ℝ,gap (-u))=∫u:ℝ,-gap u:=integral_congr_ae ((show ∀ᵐu:ℝ,u≠0 by rw [ae_iff];simp).mono fun _ hu=>gap_odd hu)
  rw [hi,integral_neg] at h;linarith
lemma boundary_bound {T:ℝ} (hT:1≤T) (u:ℝ):‖exp (-u/T)*gap u‖≤env u:=by
  have hp:0<T:=by linarith
  have hu: -u/T≤|u|:=by rw [div_le_iff₀ hp];exact (neg_le_abs u).trans (le_mul_of_one_le_right (abs_nonneg _) hT)
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
  calc _≤ exp |u| * exp (-2*|u|):=mul_le_mul (exp_le_exp.mpr hu) (gap_bound u) (abs_nonneg _) (exp_pos _).le
       _=env u:=by rw [←exp_add,env];congr 1;ring
lemma one_chart {T:ℝ} (hT:1≤T):T*(U T-1)=∫u:ℝ,exp (-u/T)*gap u:=by
  have ht:0<T:=by linarith
  let F(x:ℝ):=soft T x-expo x
  have H:=Measure.integral_comp_div F T
  rw [abs_of_pos ht,smul_eq_mul] at H
  have hi:(∫s:ℝ,F s)=U T-1:=by unfold F U;rw [integral_sub (soft_int hT) expo_int,expo_mass]
  rw [hi] at H;rw [←H];apply integral_congr_ae;apply Eventually.of_forall;intro u
  have he:2*T*(u/T)=2*u:=by field_simp
  have hn: -2*T*(u/T)= -(2*u):=by field_simp
  unfold F soft gap expo step
  dsimp only
  by_cases hu:0<u
  · rw [indicator_of_mem (show u/T∈Ioi 0 from div_pos hu ht) _,indicator_of_mem (show u∈Ioi 0 from hu) _,hn,sigmoid_def,neg_div];ring
  · rw [indicator_of_notMem (show u/T∉Ioi 0 from not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (not_lt.mp hu) ht.le)) _,indicator_of_notMem (show u∉Ioi 0 from hu) _,hn,sigmoid_def,neg_div];ring
theorem one_no_linear:Tendsto (fun T:ℝ=>T*(U T-1)) atTop (𝓝 0):=by
  have H:Tendsto (fun T:ℝ=>∫u:ℝ,exp (-u/T)*gap u) atTop (𝓝 (∫u:ℝ,gap u)):=by
    apply tendsto_integral_filter_of_dominated_convergence env
    · exact .of_forall fun T=>(show Measurable (fun u:ℝ=>exp (-u/T)) by fun_prop).mul gap_meas|>.aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT;exact .of_forall (boundary_bound hT)
    · exact env_int
    · apply Eventually.of_forall;intro u;simpa using ((tendsto_const_nhds (x:= -u)).div_atTop tendsto_id).rexp.mul_const (gap u)
  rw [gap_zero] at H;apply H.congr';filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT;exact (one_chart hT).symm
lemma one_uniform {T:ℝ} (hT:1≤T):|T*(U T-1)|≤∫u:ℝ,env u:=by
  rw [one_chart hT,←Real.norm_eq_abs];exact norm_integral_le_of_norm_le env_int (.of_forall (boundary_bound hT))
end AdS4CFT3.MassGas.Edge.Virial
