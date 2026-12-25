import AdS4CFT3.HydroElectricRNDyonicTensorClosedCutoffControl
/-!
# Frequency-uniform convergence of the true subtracted tensor current

The local-uniform Dirichlet source alone need not control a normalizable
coefficient. Subtract its exact EF carrier, then use the real radial
equation twice more: O(r⁻¹) initial residual implies O(r⁻²), hence
O(r⁻³ᐟ²), hence O(r⁻⁵ᐟ²). Its dressed momentum derivative is now
uniformly integrable. A finite-cutoff analytic observable therefore
recovers the genuine normalizable coefficient at infinity with explicit
power error O(r⁻¹ᐟ²) on each compact subset of the causal interior.
-/
noncomputable section
open Set Filter Real Complex
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
open AdS4CFT3.Scalar.Thermal UV

def remField {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) (z:ℂ):ℝ→ℂ:=
  subtracted z (infinitySource hp hot z) (incoming hp hot z)
def remCurrent {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) (z:ℂ):ℝ→ℂ:=
  J h n b z (remField hp hot z)
def remDrive {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) (z:ℂ) (r:ℝ):ℂ:=
  Jprime h n b z (remField hp hot z) r+forcing h n b z (infinitySource hp hot z) r
def stressCoefficient {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) (z:ℂ):ℂ:=
  limUnder atTop (remCurrent hp hot z)

theorem current_hol {h n b r:ℝ} (hp:0<h) (hot:0<temperature h n b) {z:ℂ} (side:z.re<0) (hr:h<r):
    AnalyticAt ℂ (fun w=>remCurrent hp hot w r) z:=by
  have D:=Jost.selected_slope_analytic (jost_background hp hot) 1 (show 0<(-z).re by simpa using neg_pos.mpr side) hr
  have d:AnalyticAt ℂ (fun ζ=>deriv (incoming hp hot ζ) r) z:=D.comp analyticAt_id.neg
  have idZ:AnalyticAt ℂ (fun ζ:ℂ=>ζ) z:=analyticAt_id
  have w:AnalyticAt ℂ (fun ζ=>weight h n b ζ r) z:=((analyticAt_const.fun_mul idZ).fun_mul analyticAt_const).cexp
  have s:=infinity_source_hol hp hot side
  have j:AnalyticAt ℂ (fun ζ=>J h n b ζ (incoming hp hot ζ) r) z:=
    ((w.fun_mul analyticAt_const).fun_mul analyticAt_const).fun_mul d
  apply (j.fun_sub ((idZ.fun_mul s).fun_mul (w.fun_mul analyticAt_const))).congr
  filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds side] with u (U:u.re<0)
  exact (dressed_at (infinitySource hp hot u) hp (incoming_spec hp hot U.le).2.2.1 hr).symm

theorem current_tends {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) {z:ℂ} (causal:z.re≤0):
    Tendsto (remCurrent hp hot z) atTop (𝓝 (stressCoefficient hp hot z)):=by
  obtain ⟨_,_,S,L⟩:=incoming_spec hp hot causal
  obtain ⟨A,j,_⟩:=driven_limit hp S L
  exact tendsto_nhds_limUnder ⟨A,j⟩

theorem bounded_current_power {h n b R:ℝ} (hp:0<h) (hot:0<temperature h n b) {W:Set ℂ}
    (r0:0≤R) (freq:∀z∈W,‖z‖≤R) (U:∀z∈W,z.re≤0):
    UniformPower W (fun z r=>remCurrent hp hot z r-stressCoefficient hp hot z) (-(1/2:ℝ)):=by
  let B:=globalCap h n b R
  have b0:0≤B:=(Real.exp_pos _).le
  have src:∀z∈W,‖infinitySource hp hot z‖≤B:=fun z Z=>closed_source_cap hp hot (U z Z) (freq z Z)
  let X:=remField hp hot;let P:=remCurrent hp hot;let G:=remDrive hp hot
  have jd:∀ᶠr:ℝ in atTop,∀z∈W,HasDerivAt (P z) (G z r) r:=by
    filter_upwards [eventually_gt_atTop h,eventually_regular h n b] with r hr A
    exact fun z Z=>driven_at (infinitySource hp hot z) hp (incoming_spec hp hot (U z Z)).2.2.1 hr A
  have hd:∀ᶠr:ℝ in atTop,∀z∈W,HasDerivAt (X z) (deriv (X z) r) r:=by
    filter_upwards [eventually_gt_atTop h] with r hr;intro z Z
    exact (subtractedD (infinitySource hp hot z) hp (incoming_spec hp hot (U z Z)).2.2.1 hr).differentiableAt.hasDerivAt
  have hlim:∀z∈W,Tendsto (X z) atTop (𝓝 0):=fun z Z=>subtractedUV (incoming_spec hp hot (U z Z)).2.2.2
  have base:∀ᶠr:ℝ in atTop,∃C:ℝ,0≤C ∧∀z∈W,‖P z r‖≤C:=by
    filter_upwards [closed_cutoff_anchor hp hot r0] with r B
    obtain ⟨C,c,F⟩:=B
    exact ⟨C,c,fun z Z=>F z (U z Z) (freq z Z)⟩
  obtain ⟨T,t,controls⟩:=outer_controls h n b R r0
  have forcing:=uniform_forcing h n b r0 b0 freq src
  have dJ (e:ℝ) (low:-3≤e) (v:UniformPower W X e):UniformPower W G (1+e):=by
    exact (v.weighted t (controls.mono (fun r C z Z=>(C z (freq z Z) (X z)).1))).add (forcing.weaken (by linarith))
  have dH (e:ℝ) (v:UniformPower W P e):UniformPower W (fun z=>deriv (X z)) (-4+e):=
    v.weighted t (controls.mono (fun r C z Z=>(C z (freq z Z) (X z)).2))
  have start:UniformPower W X 0:=by
    let cap:=globalCap h n b R
    have cp:0<cap:=Real.exp_pos _
    refine ⟨cap+B*(1+R)+1,by positivity,?_⟩
    filter_upwards [eventually_ge_atTop h,eventually_ge_atTop (1:ℝ)] with r hr ra
    intro z Z;obtain ⟨E,_,_,_⟩:=incoming_spec hp hot (U z Z)
    have Y:=compact_bound hp hot (U z Z) E (freq z Z) hr
    have i:‖((r⁻¹:ℝ):ℂ)‖≤1:=by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans ra))];exact inv_le_one_of_one_le₀ ra
    have m:=norm_sub_le (1:ℂ) (z*((r⁻¹:ℝ):ℂ))
    simp only [norm_one,norm_mul] at m
    have h0:‖1-z*((r⁻¹:ℝ):ℂ)‖≤1+R:=m.trans (add_le_add (le_refl 1) ((mul_le_mul (freq z Z) i (norm_nonneg _) r0).trans_eq (mul_one _)))
    have c:‖carrier z (infinitySource hp hot z) r‖≤B*(1+R):=by unfold carrier;rw [norm_mul];exact mul_le_mul (src z Z) h0 (norm_nonneg _) b0
    rw [Real.rpow_zero,mul_one];exact ((norm_sub_le _ _).trans (add_le_add Y c)).trans (le_add_of_nonneg_right zero_le_one)
  have step (e:ℝ) (ne:-2<e) (lo:e<1) (x:UniformPower W X e):UniformPower W X (e-1):=by
    have j:=uniform_growth jd base (dJ e (by linarith) x) (by linarith)
    have y:=uniform_decay hd (dH _ j) (by linarith) hlim
    convert y using 1 <;>ring
  have first:UniformPower W X (-1):=by simpa only [zero_sub] using step 0 (by norm_num) (by norm_num) start
  have second:UniformPower W X (-2):=by convert step (-1) (by norm_num) (by norm_num) first using 1 <;>norm_num
  have mid:UniformPower W X (-(3/2:ℝ)):=second.weaken (by norm_num)
  have last:UniformPower W X (-(5/2:ℝ)):=by convert step (-(3/2:ℝ)) (by norm_num) (by norm_num) mid using 1 <;>norm_num
  have tail:=dJ _ (by norm_num) last
  have derivative:=jd.mono (fun r D z Z=>(D z Z).sub_const (stressCoefficient hp hot z))
  have zero:∀z∈W,Tendsto (fun r=>P z r-stressCoefficient hp hot z) atTop (𝓝 0):=fun z Z=>by
    simpa only [sub_self] using (current_tends hp hot (U z Z)).sub_const (stressCoefficient hp hot z)
  convert uniform_decay derivative tail (by norm_num) zero using 1 <;>norm_num

theorem compact_current_power {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) {W:Set ℂ} (K:IsCompact W)
    (U:∀z∈W,z.re<0):
    UniformPower W (fun z r=>remCurrent hp hot z r-stressCoefficient hp hot z) (-(1/2:ℝ)):=by
  obtain ⟨M,B⟩:=K.exists_bound_of_continuousOn (continuousOn_id : ContinuousOn (fun z:ℂ=>z) W)
  exact bounded_current_power hp hot (le_max_right M 0) (fun z Z=>(B z Z).trans (le_max_left _ _)) (fun z Z=>(U z Z).le)

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
