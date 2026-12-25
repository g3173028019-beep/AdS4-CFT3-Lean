import AdS4CFT3.DiskQESAngularFinitePositiveModeAxisEnergy
import AdS4CFT3.DiskQESAngularFiniteModeRimFluxLimit

/-!
# Actual axis trace of an arbitrary positive finite-energy classical mode
The physical axis coefficient degenerates, so a finite
radial energy alone does not force an ordinary bounded
mode. Positive frequency also carries finite angular energy.
Together, the integrable derivative of squared height gives
a finite genuine squared-height axis limit. Any strictly
positive such limit contradicts the actual logarithmic
divergence of the angular energy ∫du/u after the reflected
coordinate u=1−t. Thus the true positive-mode height tends
to zero at the physical axis, with no extra endpoint premise.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem physical_axis_angular_weight_lower {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    1/(2*(1-t))≤angularWeight t := by
  have P:0<t^2*ang t:=mul_pos (sq_pos_of_pos T.1) (ang_pos T)
  unfold angularWeight
  apply one_div_le_one_div_of_le P
  have A:0≤ang t:=(ang_pos T).le
  have B:t^2≤1:=pow_le_one₀ T.1.le T.2.le
  have C:=mul_le_mul_of_nonneg_right B A
  unfold ang at C ⊢
  nlinarith only [C,sq_nonneg (1-t)]

theorem actual_finite_positive_mode_axis_squared_limit {q : ℕ} (Q : 0<q) {u : ℝ→ℝ}
    (U : radialC2 u)
    (R : IntegrableOn (fun t=>radialWeight t*(deriv u t)^2) (Ioo (0:ℝ) 1) volume)
    (A : IntegrableOn (fun t=>(q:ℝ)^2*angularWeight t*(u t)^2) (Ioo (0:ℝ) 1) volume):
    ∃ℓ:ℝ,Tendsto (fun s=>(u (1-s))^2) (𝓝[>] (0:ℝ)) (𝓝 ℓ) := by
  have D0:=positive_mode_squared_height_derivative_integrable Q U R A
  have D1:IntervalIntegrable (fun t=>2*u t*deriv u t) volume 0 1:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr D0
  have D2:IntervalIntegrable (fun t=> -(2*u (1-t)*deriv u (1-t))) volume 0 1:=by
    change IntervalIntegrable (-(fun t=>2*u (1-t)*deriv u (1-t))) volume 0 1
    simpa only [sub_self,sub_zero] using ((D1.comp_sub_left 1).symm).neg
  have E:∀t∈Ioo (0:ℝ) 1,HasDerivAt (fun s=>(u (1-s))^2)
      (-(2*u (1-t)*deriv u (1-t))) t:=by
    intro t T
    have X:1-t∈Ioo (0:ℝ) 1:=⟨sub_pos.mpr T.2,by linarith only [T.1]⟩
    have K:HasDerivAt (fun s:ℝ=>1-s) (-1) t:=by simpa using (hasDerivAt_id' t).const_sub 1
    have L:=((U (1-t) X).1.hasDerivAt.comp t K).fun_pow 2
    apply L.congr_deriv
    simp only [Function.comp_apply,Nat.reduceSubDiff,pow_one]
    ring
  exact actual_integrable_current_rim_limit zero_lt_one E D2

theorem actual_finite_positive_mode_axis_squared_zero {q : ℕ} (Q : 0<q) {u : ℝ→ℝ} {ℓ : ℝ}
    (L : Tendsto (fun s=>(u (1-s))^2) (𝓝[>] (0:ℝ)) (𝓝 ℓ))
    (A : IntegrableOn (fun t=>(q:ℝ)^2*angularWeight t*(u t)^2) (Ioo (0:ℝ) 1) volume):
    ℓ=0 := by
  have LN:0≤ℓ:=ge_of_tendsto L (Eventually.of_forall fun _=>sq_nonneg _)
  by_contra N
  have P:0<ℓ:=lt_of_le_of_ne LN (Ne.symm N)
  have P0:ℓ/2<ℓ:=by linarith only [P]
  have T:∀ᶠs:ℝ in 𝓝[>] (0:ℝ),ℓ/2<(u (1-s))^2:=L.eventually (lt_mem_nhds P0)
  obtain ⟨d,D,K⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp T
  have D0:0<d:=D
  let s:=min (d/2) (1/2)
  have S:0<s:=lt_min (by linarith only [D0]) (by norm_num)
  have SD:s<d:=(min_le_left _ _).trans_lt (by linarith only [D0])
  have S1:s<1:=(min_le_right _ _).trans_lt (by norm_num)
  let c:=(q:ℝ)^2*ℓ/4
  have Q0:0<(q:ℝ):=Nat.cast_pos.mpr Q
  have c0:0<c:=by unfold c;positivity
  let F:=fun t=>(q:ℝ)^2*angularWeight (1-t)*(u (1-t))^2
  have IA:IntervalIntegrable (fun t=>(q:ℝ)^2*angularWeight t*(u t)^2) volume 0 1:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr A
  have IF:IntervalIntegrable F volume 0 1:=by simpa only [sub_self,sub_zero] using (IA.comp_sub_left 1).symm
  have I:IntegrableOn F (Ioo (0:ℝ) 1) volume:=(intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp IF
  let V:=∫t in Ioo (0:ℝ) 1,F t
  have FN:∀t∈Ioo (0:ℝ) 1,0≤F t:=by
    intro t T0
    have X:1-t∈Ioo (0:ℝ) 1:=⟨sub_pos.mpr T0.2,by linarith only [T0.1]⟩
    have W:0<angularWeight (1-t):=one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))
    unfold F;positivity
  have B:∀r∈Ioo (0:ℝ) s,c*(log s-log r)≤V:=by
    intro r R
    have M:Ioc r s⊆Ioo (0:ℝ) 1:=fun t T=>⟨R.1.trans T.1,T.2.trans_lt S1⟩
    have G:IntegrableOn (fun t=>c/t) (Ioc r s) volume:=by
      have C:ContinuousOn (fun x:ℝ=>c/x) (Icc r s):=continuousOn_const.div continuous_id.continuousOn (fun x X=>(R.1.trans_le X.1).ne')
      exact (C.intervalIntegrable_of_Icc R.2.le).1
    have B0:(∫t in Ioc r s,c/t)≤∫t in Ioc r s,F t:=by
      apply setIntegral_mono_on G (I.mono_set M) measurableSet_Ioc
      intro t T
      have T0:=M T
      have X:1-t∈Ioo (0:ℝ) 1:=⟨sub_pos.mpr T0.2,by linarith only [T0.1]⟩
      have W:=physical_axis_angular_weight_lower X
      have W0:1/(2*t)≤angularWeight (1-t):=by simpa only [sub_sub_cancel] using W
      have U0:ℓ/2≤(u (1-t))^2:=(K ⟨T0.1,T.2.trans_lt SD⟩).le
      have C:=mul_le_mul W0 U0 (by positivity) (one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))).le
      unfold c F
      calc
        _=(q:ℝ)^2*((1/(2*t))*(ℓ/2)):=by ring
        _≤(q:ℝ)^2*(angularWeight (1-t)*(u (1-t))^2):=mul_le_mul_of_nonneg_left C (sq_nonneg _)
        _=_:=by ring
    have B1:(∫t in Ioc r s,F t)≤V:=by
      apply setIntegral_mono_set I
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t T
        exact FN t T
      · exact ae_of_all _ M
    have E:(∫t in Ioc r s,c/t)=c*(log s-log r):=by
      rw [←intervalIntegral.integral_of_le R.2.le]
      simp_rw [div_eq_mul_inv]
      rw [intervalIntegral.integral_const_mul,integral_inv_of_pos R.1 S,log_div S.ne' R.1.ne']
    exact E ▸ B0.trans B1
  have Z:∀ᶠr:ℝ in 𝓝[>] (0:ℝ),log r<log s-V/c:=
    tendsto_log_nhdsGT_zero.eventually_lt_atBot _
  have M0:∀ᶠr:ℝ in 𝓝[>] (0:ℝ),r∈Ioo (0:ℝ) s:=Ioo_mem_nhdsGT S
  obtain ⟨r,R,Zr⟩:=(M0.and Z).exists
  have E:c*(V/c)=V:=by field_simp [c0.ne']
  have C:=mul_lt_mul_of_pos_left (by linarith only [Zr] : V/c<log s-log r) c0
  rw [E] at C
  exact (not_lt_of_ge (B r R)) C

theorem finite_positive_mode_actual_axis_zero {q : ℕ} (Q : 0<q) {u : ℝ→ℝ}
    (U : radialC2 u)
    (R : IntegrableOn (fun t=>radialWeight t*(deriv u t)^2) (Ioo (0:ℝ) 1) volume)
    (A : IntegrableOn (fun t=>(q:ℝ)^2*angularWeight t*(u t)^2) (Ioo (0:ℝ) 1) volume):
    Tendsto u (𝓝[<] (1:ℝ)) (𝓝 0) := by
  obtain ⟨ℓ,L⟩:=actual_finite_positive_mode_axis_squared_limit Q U R A
  rw [actual_finite_positive_mode_axis_squared_zero Q L A] at L
  have M:Tendsto (fun s:ℝ=>1-s) (𝓝[<] (1:ℝ)) (𝓝[>] (0:ℝ)):=by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have Z:Tendsto (fun t:ℝ=>t) (𝓝[<] (1:ℝ)) (𝓝 1):=nhdsWithin_le_nhds
      simpa only [sub_self] using Z.const_sub (1:ℝ)
    · filter_upwards [self_mem_nhdsWithin] with t T
      exact sub_pos.mpr (show t<1 from T)
  have V:Tendsto (fun t=>(u t)^2) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    apply (L.comp M).congr
    intro t
    change (u (1-(1-t)))^2=(u t)^2
    rw [sub_sub_cancel]
  have C:Tendsto (fun t=>sqrt ((u t)^2)) (𝓝[<] (1:ℝ)) (𝓝 (sqrt 0)):=
    continuous_sqrt.continuousAt.tendsto.comp V
  rw [sqrt_zero] at C
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply C.congr
  intro t
  change sqrt ((u t)^2)=‖u t‖
  rw [sqrt_sq_eq_abs,Real.norm_eq_abs]

#print axioms finite_positive_mode_actual_axis_zero
end AdS4CFT3.DiskQES.Angular
