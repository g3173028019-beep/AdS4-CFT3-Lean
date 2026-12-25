import AdS4CFT3.TwistedGeneralLevelAngleSamples
/-! Bulk mean-square angular selection for every fixed positive level. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Real Filter Finset
open scoped Topology
open AdS4CFT3.TwistedContinuumCertificate
local notation "Λ" => AdS4CFT3.TwistedContinuumCertificate.L
def levelLineFit {N:ℕ}(C:ℕ)(R:ℝ)(w:Point N):ℝ:=levelFitError C R w (fun i=>b (levelRadialX C w i))
theorem level_lineFit_nonneg {N:ℕ}(C:ℕ)(R:ℝ)(w:Point N):0≤levelLineFit C R w:=by
  unfold levelLineFit levelFitError;apply div_nonneg _ (by positivity);apply sum_nonneg;intro i _;split_ifs <;>positivity
theorem level_bulk_angle_eventually (C:ℕ)(cp:0<C){R ε:ℝ}(r0:0≤R)(rr:R<Λ)(ep:0<ε):
    ∀ᶠ N:ℕ in atTop,∀w:Point N,State (levelTime C cp) w→levelLineFit C R w<ε:=by
  let η:=lineSlope*(Λ-R)
  let K:=localCurv η/8/sqrt (C:ℝ)
  let σ:=ε/(8*poorCellCost)
  have ηp:0<η:=mul_pos lineSlope_pos (sub_pos.mpr rr)
  have ηb:η≤Real.pi/2:=by have H:=mul_le_mul_of_nonneg_left (show Λ-R≤Λ by linarith) lineSlope_pos.le;rw [edge_angle] at H;dsimp [η];linarith [Real.pi_pos]
  have cp0:0<sqrt (C:ℝ):=sqrt_pos.mpr (by exact_mod_cast cp)
  have kp:0<K:=div_pos (div_pos (localCurv_pos ηp ηb) (by norm_num)) cp0
  have sp:0<σ:=by dsimp [σ];positivity [poorCellCost_pos]
  have eq:2*(poorCellCost*σ)=ε/4:=by unfold σ;field_simp [poorCellCost_pos.ne'] <;>ring
  let cost:=fun M:ℕ=>2*(binWidth M*(Real.pi/4))/(K*σ)+2*(lineSlope*binWidth M)^2
  have cl:Tendsto cost atTop (𝓝 0):=by
    have h1:=((meshwidth_vanishes.mul_const (Real.pi/4)).const_mul 2).div_const (K*σ)
    have h2:=((meshwidth_vanishes.const_mul lineSlope).pow 2).const_mul 2
    simpa [cost] using h1.add h2
  obtain ⟨M,mp,small,cheap⟩:=((eventually_gt_atTop (0:ℕ)).and ((meshwidth_vanishes.eventually_lt_const (half_pos (sub_pos.mpr rr))).and (cl.eventually_lt_const (show 0<ε/4 by positivity)))).exists
  have lim:=((angleMeshError_lim M).pow 2).const_mul 2
  let z:=ε*(K*σ)/16
  have zp:0<z:=by dsimp [z];positivity
  have ctol:2*(lineSlope*binWidth M)^2<2*(lineSlope*binWidth M)^2+ε/4:=by linarith
  filter_upwards [eventually_gt_atTop (0:ℕ),level_sampling_gap_eventually C cp mp zp,lim.eventually_lt_const ctol] with N np sg ae
  intro w S;let p:=levelSampledAngle C mp w
  have a:=level_fit_to_line C mp np w rr small.le
  have h:=level_fit_bound cp S np (level_sampledAngle_ok C mp w) rr sp ηp ηb (fun i hi=>(level_sampled_angle_est C mp w rr small.le i hi).1)
  have hh: sqrt (C:ℝ)*(levelSamplingGap C mp w)/((localCurv η/8)*σ)=levelSamplingGap C mp w/(K*σ):=by dsimp [K];simp only [div_eq_mul_inv,mul_inv_rev,inv_inv];ring
  change levelFitError C R w p≤poorCellCost*σ+sqrt (C:ℝ)*levelSamplingGap C mp w/((localCurv η/8)*σ) at h
  rw [hh] at h
  have v:=div_le_div_of_nonneg_right (sg w S) (mul_pos kp sp).le
  have va:(binWidth M*(Real.pi/4)+z)/(K*σ)=binWidth M*(Real.pi/4)/(K*σ)+ε/16:=by unfold z;field_simp [kp.ne',sp.ne'] <;>ring
  rw [va] at v
  change 2*angleMeshError N M^2<2*(lineSlope*binWidth M)^2+ε/4 at ae
  change 2*(binWidth M*(Real.pi/4))/(K*σ)+2*(lineSlope*binWidth M)^2<ε/4 at cheap
  change levelLineFit C R w≤2*levelFitError C R w p+2*angleMeshError N M^2 at a
  rw [show 2*(binWidth M*(Real.pi/4))/(K*σ)=2*(binWidth M*(Real.pi/4)/(K*σ)) by ring] at cheap
  linarith only [eq,h,v,ae,cheap,a,ep]
theorem level_bulk_angle_limit (C:ℕ)(cp:0<C)(w:(N:ℕ)→Point N)(S:∀N,State (levelTime C cp) (w N)){R:ℝ}(r0:0≤R)(rr:R<Λ):
    Tendsto (fun N=>levelLineFit C R (w N)) atTop (𝓝 0):=by
  rw [Metric.tendsto_nhds];intro ε ep;filter_upwards [level_bulk_angle_eventually C cp r0 rr ep] with N h
  simpa [Real.dist_eq,abs_of_nonneg (level_lineFit_nonneg C _ _)] using h (w N) (S N)

#print axioms level_bulk_angle_limit
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
