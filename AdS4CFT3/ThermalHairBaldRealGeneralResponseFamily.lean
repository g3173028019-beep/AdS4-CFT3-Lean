import AdS4CFT3.ThermalHairBaldRealGeneralSelectedMode
import AdS4CFT3.ThermalHairBaldRealGeneralLargeGrowthBound

/-!
# The genuine general-radius real Robin response family

The two analytic complex coefficients of the actual normalized
ingress are projected to real α and β on the real growth axis.
The real master positivity forces α>0 there. This identifies a
continuous real response at all z≥0, including the true static
endpoint. The Wronskian gives strict decrease in frequency;
the fixed-cut comparison forces the lower range to minus infinity.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.RealGeneral
open Set Filter Real
open scoped Topology

variable {R lam : ℝ} (rp : 0<R) (hot : 1<3*R^2)

structure ResponseFamily (R lam : ℝ) (rp : 0<R) (hot : 1<3*R^2) where
  source : ℂ→ℂ
  response : ℂ→ℂ
  sourceContinuous : ContinuousOn source Jost.retardedDomain
  responseContinuous : ContinuousOn response Jost.retardedDomain
  analytic : ∀v : ℂ,0<v.re → AnalyticAt ℂ source v ∧ AnalyticAt ℂ response v
  trace : ∀v : ℂ,0≤v.re → Jost.BFTrace
    (Jost.outgoingField (actual_background (lam:=lam) rp hot) 1 v) (source v) (response v)

theorem exists_response_family (lp : 0<lam) (warm : 6≤4*lam+9*R^2):
    Nonempty (ResponseFamily R lam rp hot):=by
  obtain ⟨A,B,CA,CB,D,E⟩:=actual_general_complex_trace_family rp hot lp warm
  exact ⟨⟨A,B,CA,CB,D,E⟩⟩

variable {rp hot}
def ResponseFamily.α (F : ResponseFamily R lam rp hot) (z : ℝ):ℝ:=(F.source (z:ℂ)).re
def ResponseFamily.β (F : ResponseFamily R lam rp hot) (μ z : ℝ):ℝ:=
  (F.response (z:ℂ)).re+F.α z*log μ
def ResponseFamily.ratio (F : ResponseFamily R lam rp hot) (μ z : ℝ):ℝ:=F.β μ z/F.α z

theorem ResponseFamily.real_physical_trace (F : ResponseFamily R lam rp hot) {μ z : ℝ}
    (mp : 0<μ) (zp : 0≤z):
    let M:=selectedIncoming (lam:=lam) rp hot zp
    RealWeyl.StrongBF (fun r=>log (r/μ)) (canonicalY M.phi) (originalN R M.phi M.mom) (F.α z) (F.β μ z):=by
  have H:=selected_real_BF_trace (lam:=lam) rp hot zp (F.trace (z:ℂ) (by simpa))
  have B:RealWeyl.StrongBF (fun r=>log (r/1))
      (canonicalY (selectedIncoming (lam:=lam) rp hot zp).phi)
      (originalN R (selectedIncoming (lam:=lam) rp hot zp).phi (selectedIncoming (lam:=lam) rp hot zp).mom)
      (F.α z) ((F.response (z:ℂ)).re):=by simpa only [div_one,ResponseFamily.α] using H
  simpa [ResponseFamily.β,div_one] using ZeroBalanced.physical_BF_scale_change zero_lt_one mp B

theorem ResponseFamily.real_master_trace (F : ResponseFamily R lam rp hot) {μ z : ℝ}
    (mp : 0<μ) (zp : 0≤z):
    let M:=selectedIncoming (lam:=lam) rp hot zp
    RealWeyl.StrongBF (fun r=>log (r/μ)) M.Y M.P (F.α z) (F.β μ z):=
  physical_BF_to_canonical rp hot mp (F.real_physical_trace mp zp)

theorem ResponseFamily.real_source_positive (F : ResponseFamily R lam rp hot)
    (lp : 0<lam) (warm : 6≤4*lam+9*R^2) {z : ℝ} (zp : 0≤z):
    0<F.α z:=by
  let M:=selectedIncoming (lam:=lam) rp hot zp
  have P:=M.globally_positive rp hot lp warm zp
  have T:=F.real_master_trace zero_lt_one zp
  exact RealWeyl.positive_source rp hot lp warm (M.mode rp hot)
    ((show ∀ᶠ r in 𝓝[>]R,r∈Ioi R from self_mem_nhdsWithin).mono (fun r h=>P r h))
    (T.momentum_limit (RealWeyl.physical_log_limit zero_lt_one))

theorem ResponseFamily.α_continuous (F : ResponseFamily R lam rp hot):
    ContinuousOn F.α (Ici 0):=by
  have m:MapsTo (fun z : ℝ=>(z:ℂ)) (Ici 0) Jost.retardedDomain:=by
    intro z h;simpa [Jost.retardedDomain] using h
  exact Complex.continuous_re.comp_continuousOn (F.sourceContinuous.comp Complex.continuous_ofReal.continuousOn m)

theorem ResponseFamily.β_continuous (F : ResponseFamily R lam rp hot) (μ : ℝ):
    ContinuousOn (F.β μ) (Ici 0):=by
  have m:MapsTo (fun z : ℝ=>(z:ℂ)) (Ici 0) Jost.retardedDomain:=by
    intro z h;simpa [Jost.retardedDomain] using h
  have H:=Complex.continuous_re.comp_continuousOn (F.responseContinuous.comp Complex.continuous_ofReal.continuousOn m)
  exact H.add (F.α_continuous.mul continuousOn_const)

theorem ResponseFamily.ratio_continuous (F : ResponseFamily R lam rp hot)
    (lp : 0<lam) (warm : 6≤4*lam+9*R^2) (μ : ℝ):ContinuousOn (F.ratio μ) (Ici 0):=
  (F.β_continuous μ).div F.α_continuous (fun _ h=>(F.real_source_positive lp warm h).ne')

theorem different_growth_horizon {z t : ℝ} (zp : 0≤z) (zt : z<t):
    let M:=selectedIncoming (lam:=lam) rp hot zp
    let N:=selectedIncoming (lam:=lam) rp hot ((zp.trans_lt zt).le)
    Tendsto (RealWeyl.wronskian M.Y M.P N.Y N.P) (𝓝[>]R) (𝓝 0):=by
  let M:=selectedIncoming (lam:=lam) rp hot zp
  let N:=selectedIncoming (lam:=lam) rp hot ((zp.trans_lt zt).le)
  have n:=N.growth_tip rp hot (zp.trans_lt zt)
  unfold RealWeyl.wronskian
  rcases eq_or_lt_of_le zp with e|e
  · subst z
    have m:=M.static_tip rp
    simpa using (m.1.mul n.2).sub (m.2.mul n.1)
  · have m:=M.growth_tip rp hot e
    simpa using (m.1.mul n.2).sub (m.2.mul n.1)

theorem ResponseFamily.ratio_strictly_descends (F : ResponseFamily R lam rp hot)
    (lp : 0<lam) (warm : 6≤4*lam+9*R^2) {μ : ℝ} (mp : 0<μ):
    StrictAntiOn (F.ratio μ) (Ici 0):=by
  intro z zp t tp zt
  let M:=selectedIncoming (lam:=lam) rp hot (show 0≤z from zp)
  let N:=selectedIncoming (lam:=lam) rp hot (show 0≤t from tp)
  have P:=M.globally_positive rp hot lp warm zp
  have Q:=N.globally_positive rp hot lp warm tp
  exact RealWeyl.strict_robin_order rp hot zp zt
    (M.mode rp hot) (N.mode rp hot) (fun r h=>(P r h).1) (fun r h=>(Q r h).1)
    (F.real_source_positive lp warm zp) (F.real_source_positive lp warm tp)
    (RealWeyl.physical_log_limit mp) (F.real_master_trace mp zp) (F.real_master_trace mp tp)
    (different_growth_horizon zp zt)

theorem ResponseFamily.ratio_tends_atBot (F : ResponseFamily R lam rp hot)
    (lp : 0<lam) (warm : 6≤4*lam+9*R^2) {μ : ℝ} (mp : 0<μ):
    Tendsto (F.ratio μ) atTop atBot:=by
  apply tendsto_atBot.mpr
  intro c
  obtain ⟨b₀,h₀,b₁,K⟩:=kinetic_fixed_tail rp hot
  have L:Tendsto (fun b=>log (b/μ)) atTop atTop:=Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const mp)
  obtain ⟨b,hb,lb⟩:=((eventually_ge_atTop b₀).and ((tendsto_atTop.mp L (2-c)))).exists
  have er:=h₀.trans_le hb
  have bp:=rp.trans er
  have one:1≤b:=b₁.trans hb
  have cap:∀r≥b,RealWeyl.kinetic R r≤1/r+2/r^3:=fun r h=>K r (hb.trans h)
  let C:=(b+1)^3+|mass R|
  have T:Tendsto (fun z : ℝ=>C/z^2) atTop (𝓝 0):=by
    have j:=((tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2).const_mul C
    have e:Tendsto (fun z : ℝ=>C*z⁻¹^2) atTop (𝓝 0):=by simpa using j
    apply e.congr'
    filter_upwards with z
    rw [div_eq_mul_inv,inv_pow]
  filter_upwards [eventually_gt_atTop (0:ℝ),T.eventually (Iic_mem_nhds (by norm_num : (0:ℝ)<1))] with z zp h
  let M:=selectedIncoming (lam:=lam) rp hot zp.le
  have J:=growth_response_cut_bound rp hot lp warm mp (M.mode rp hot)
    (M.globally_positive rp hot lp warm zp.le) (F.real_source_positive lp warm zp.le) zp
    (F.real_master_trace mp zp.le) er cap
  have b2:1/b^2≤1:=(div_le_iff₀ (pow_pos bp 2)).mpr (by nlinarith)
  change F.ratio μ z≤c
  unfold ResponseFamily.ratio
  dsimp [C] at h
  linarith

#print axioms ResponseFamily.real_source_positive
#print axioms ResponseFamily.ratio_continuous
#print axioms ResponseFamily.ratio_strictly_descends
#print axioms ResponseFamily.ratio_tends_atBot
end AdS4CFT3.Scalar.Thermal.BF.RealGeneral
