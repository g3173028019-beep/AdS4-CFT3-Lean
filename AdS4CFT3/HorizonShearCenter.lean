import AdS4CFT3.HorizonShearPhysical
/-! # Nonvanishing Jacobian factors at the chaos point
The regular odd mode is *derived* to be exp ∫(u+2)/(1+u+u²).
Hence M_*<0 and L_*>0, separating the physical pole and zero tangents. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hor.OddK
open Master SoundK
def beta(u:ℝ):=(u+2)/gg u
def core(u:ℝ):=Real.exp (∫v in (1:ℝ)..u,beta v)
lemma betaC:Continuous beta:=by unfold beta gg;fun_prop (disch:=intro u;exact (gg_pos u).ne')
lemma coreD(u:ℝ):HasDerivAt core (core u*beta u) u:=((betaC.integral_hasStrictDerivAt 1 u).hasDerivAt).exp
lemma coreC:Continuous core:=continuous_iff_continuousAt.mpr fun u=>(coreD u).continuousAt
@[simp] lemma core1:core 1=1:=by simp[core]
lemma centerK:allowed (-3):=by norm_num[allowed]
lemma algebraic_constant{K:ℝ}(hk:allowed K)(hs:1≤Darboux.special K){u:ℝ}(hu:u∈Ico (0:ℝ) 1):
 sound (Darboux.special K) K u= -(2*Darboux.special K)*Darboux.delta K:=by
  have d(t:ℝ)(h:t∈Ico (0:ℝ) 1):HasDerivAt (sound (Darboux.special K) K) 0 t:=by
    simpa only [soundP,Darboux.one,Darboux.x,sub_self,zero_mul] using (equation hs hk).yd t h
  have l:Tendsto (fun _:ℝ=>sound (Darboux.special K) K u) (𝓝[<]1) (𝓝 (-(Darboux.special K+Darboux.special K)*Darboux.delta K)):=
     (sound_limit hs hk).congr' (left_dom.mono fun v h=>Paths.constant (convex_Ico 0 1) d ⟨h.1.le,h.2⟩ hu)
  calc _ = _:=tendsto_nhds_unique tendsto_const_nhds l
       _ = _:=by ring
lemma center_zero{u:ℝ}(h:u∈Ico (0:ℝ) 1):sound Paths.star (-3) u=0:=by
  have sp:Darboux.special (-3)=Paths.star:=by norm_num [Paths.star,Darboux.special]
  simpa [sp,Darboux.delta] using algebraic_constant centerK (sp.symm ▸ Paths.low) h
lemma beta_mom{u:ℝ}(h:u∈Ico (0:ℝ) 1):mom Paths.star (-3) u=beta u*field Paths.star (-3) u:=by
  have e:=center_zero h
  have eq:sound Paths.star (-3) u= -3*(1-u)^2*(gg u*mom Paths.star (-3) u-(u+2)*field Paths.star (-3) u):=by
    unfold sound Darboux.even Darboux.special Paths.star den ff gg;ring
  rw[eq] at e
  have b:=((mul_eq_zero.mp e).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_pos.mpr h.2).ne')))
  unfold beta;field_simp [(gg_pos u).ne'];linear_combination b
theorem center_field{u:ℝ}(h:u∈Ico (0:ℝ) 1):field Paths.star (-3) u=core u:=by
  have d(v:ℝ)(hv:v∈Ico (0:ℝ) 1):HasDerivAt (fun t=>field Paths.star (-3) t/core t) 0 v:=by
    apply ((fieldD (K:=(-3:ℝ)) Paths.low hv).fun_div (coreD v) (Real.exp_pos _).ne').congr_deriv
    rw [beta_mom hv];ring
  have l:Tendsto (fun _:ℝ=>field Paths.star (-3) u/core u) (𝓝[<]1) (𝓝 1):=by
    have p:0<core 1:=Real.exp_pos _
    have t: Tendsto (fun v:ℝ=>field Paths.star (-3) v/core v) (𝓝[<]1) (𝓝 1):=by change Tendsto (field Paths.star (-3)/core) _ _;simpa only [core1,div_one] using (field_limit Paths.low centerK).div ((coreC.continuousAt (x:=1)).tendsto.mono_left nhdsWithin_le_nhds) p.ne'
    exact t.congr' (left_dom.mono fun v hv=>Paths.constant (convex_Ico 0 1) d ⟨hv.1.le,hv.2⟩ h)
  exact (div_eq_one_iff_eq (Real.exp_pos _).ne').mp (tendsto_nhds_unique tendsto_const_nhds l)
theorem center_M:M Paths.star (-3)= -9*core 0:=by
  have h:(0:ℝ)∈Ico 0 1:=by norm_num
  rw[M,beta_mom h,center_field h];norm_num [beta,gg] <;> ring
theorem center_L:0<L Paths.star (-3):=by
  have z:(0:ℝ)∈Ico 0 1:=by norm_num
  have mon:MonotoneOn core (Icc (0:ℝ) 1):=by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) coreC.continuousOn (fun x _=>(coreD x).hasDerivWithinAt)
    intro x hx;have a:0≤x:=(interior_subset hx).1
    unfold beta;exact mul_nonneg (Real.exp_pos _).le (div_nonneg (by linarith) (gg_pos _).le)
  have i:=intervalIntegral.integral_mono_on (μ:=volume) zero_le_one (f:=fun _:ℝ=>core 0) (g:=core)
    (intervalIntegrable_const) (coreC.intervalIntegrable ..) (fun x hx=>mon (by norm_num) hx hx.1)
  have I:(∫v in (0:ℝ)..1,field Paths.star (-3) v)=∫v in (0:ℝ)..1,core v:=by
    apply intervalIntegral.integral_congr;intro v hv;rw [uIcc_of_le zero_le_one] at hv
    rcases hv.2.eq_or_lt with rfl|vl
    · simp
    · exact center_field ⟨hv.1,vl⟩
  simp only [intervalIntegral.integral_const,sub_zero,one_smul] at i
  rw [L,center_field z,I];nlinarith [show 0<core 0 from Real.exp_pos _]
end AdS4CFT3.Planar.Hor.OddK
