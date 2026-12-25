import Mathlib.Analysis.Convex.Deriv
import AdS4CFT3.ScalarEuler
import AdS4CFT3.ScalarCritical
import AdS4CFT3.ScalarProfileSlope

/-! The BF endpoint is not the s→0 value of the source-normalized profile.
Its nonzero-momentum regular solution has a log source, its own canonical
coordinate, and a scale-dependent finite partner. -/
namespace AdS4CFT3.Scalar
open AdS4CFT3.CFT Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

private def B (b t:ℝ):=exp (-t-b/t)
private theorem Bint {b:ℝ}(hb:0<b):IntegrableOn (B b) (Ioi 0) := by
  apply (integrableOn_exp_neg_Ioi 0).mono' (show Measurable (B b) by unfold B;fun_prop).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
  rw [Real.norm_of_nonneg (show 0≤B b t from (exp_pos _).le)]
  exact exp_le_exp.mpr (sub_le_self _ (div_nonneg hb.le (le_of_lt ht)))

private theorem B2int {b:ℝ}(hb:0<b):
    IntegrableOn (fun t:ℝ=>B b t/t^2) (Ioi 0) ∧ (∫ t:ℝ in Ioi 0,B b t/t^2)=modeProfile 1 b/b := by
  have hinv (t:ℝ)(ht:0<t):B b (b/t)=B b t := by unfold B;congr 1;field_simp[ht.ne',hb.ne'];ring
  obtain ⟨hi,he⟩:=schwinger_inversion hb (B b) (Bint hb)
  have hur: (fun t:ℝ=> (b/t^2*B b (b/t))/b) =ᵐ[volume.restrict (Ioi (0:ℝ))] fun t=>B b t/t^2 := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    rw [hinv t ht];field_simp[hb.ne']
  constructor
  · exact (hi.div_const _).congr hur
  · rw [←integral_congr_ae hur,integral_div,he];simp [modeProfile,B]

/-- Off-shell Schwinger reciprocity gives the next derivative without
assuming any Bessel equation: b U₁″(b)=U₁(b). -/
theorem first_profile_second_derivative {b:ℝ}(hb:0<b):
    HasDerivAt (deriv (modeProfile 1)) (modeProfile 1 b/b) b := by
  let F:=fun (v t:ℝ)=> -B v t/t
  let D:=fun (v t:ℝ)=>B v t/t^2
  have Biff : deriv (modeProfile 1)=ᶠ[𝓝 b] fun u:ℝ=>∫t in Ioi 0,F u t := by
    filter_upwards [lt_mem_nhds hb] with u hu;rw [(resonant_slope_integral hu).2.deriv,←integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioi;intro t _;unfold F B;rw [neg_div]
  have hdiff (u t:ℝ): HasDerivAt (fun v=>F v t) (D u t) u := by
    apply (((((hasDerivAt_const u (-t)).sub ((hasDerivAt_id u).div_const t)).exp).neg).div_const t).congr_deriv
    unfold D B;dsimp;ring
  obtain ⟨_,hd⟩:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume.restrict (Ioi (0:ℝ))) (F:=F) (F':=D)
    (bound:=D (b/2)) (Ioi_mem_nhds (half_lt_self hb)) (Eventually.of_forall (fun u=>(show Measurable (F u) by unfold F B;fun_prop).aestronglyMeasurable)) (by
      apply (resonant_slope_integral hb).1.neg.congr;exact Eventually.of_forall (fun t=>by change -(exp (-t-b/t)/t)= -exp (-t-b/t)/t;rw [neg_div]))
    (show Measurable (D b) by unfold D B;fun_prop).aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
      intro u hu;rw [Real.norm_of_nonneg (show 0≤D u t from div_nonneg (exp_pos _).le (sq_nonneg _))]
      exact div_le_div_of_nonneg_right (exp_le_exp.mpr (sub_le_sub_left (div_le_div_of_nonneg_right (le_of_lt hu) (le_of_lt ht)) _)) (sq_nonneg _))
    (B2int (half_pos hb)).1 (Eventually.of_forall (fun t u _=>hdiff u t))
  have he:(∫t in Ioi 0,D b t)=modeProfile 1 b/b := (B2int hb).2
  rw [he] at hd;exact hd.congr_of_eventuallyEq Biff

/-- Log-radial coordinate r=log z; normalization corresponds to leading
boundary source + z^(3/2) log z. w=|k|²/4. -/
def bfRegularLog (w r:ℝ):=deriv (modeProfile 1) (w*exp (2*r))/2
def bfRegularMode (w:ℝ):=bfLift (bfRegularLog w)

private theorem Be (w r:ℝ):HasDerivAt (fun t:ℝ=>w*exp (2*t)) (2*(w*exp (2*r))) r := by
  apply (((hasDerivAt_id r).const_mul 2).exp.const_mul w).congr_deriv;dsimp;ring
private theorem We {w:ℝ}(hw:0<w)(r:ℝ):HasDerivAt (bfRegularLog w) (modeProfile 1 (w*exp (2*r))) r := by
  have hb:=mul_pos hw (exp_pos (2*r))
  apply (((first_profile_second_derivative hb).comp r (Be w r)).div_const 2).congr_deriv
  field_simp[hb.ne',hw.ne']
private theorem Wde {w:ℝ}(hw:0<w)(r:ℝ):HasDerivAt (deriv (bfRegularLog w)) (4*(w*exp (2*r))*bfRegularLog w r) r := by
  have he : deriv (bfRegularLog w)=fun t:ℝ=>modeProfile 1 (w*exp (2*t)) := funext (fun t=>(We hw t).deriv)
  rw [he];apply (((resonant_profile_differentiable (mul_pos hw (exp_pos _))).hasDerivAt.comp r (Be w r))).congr_deriv
  unfold bfRegularLog;ring

private theorem bulkArg {z:ℝ}(hz:0<z):exp (2*log z)=z^2 := by rw [two_mul,exp_add,exp_log hz,pow_two]

/-- Actual positive-depth KG equation at μ=−9/4, using the radial momentum
q²=4w. Both ordinary radial derivatives are computed by Lean. -/
theorem bf_nonzero_mode_solves {w q z:ℝ}(hw:0<w)(hq:q^2=4*w)(hz:0<z):
    radialKG (-(9/4)) q (bfRegularMode w) z=0 := by
  have hW:Differentiable ℝ (bfRegularLog w):=fun r=>(We hw r).differentiableAt
  have hD:Differentiable ℝ (deriv (bfRegularLog w)):=fun r=>(Wde hw r).differentiableAt
  rw [bfRegularMode,radialKG_bfLift _ _ hW hD hz,(Wde hw _).deriv,bulkArg hz,hq];ring

theorem bf_nonzero_scaled {w z:ℝ}(hz:0<z):
    bfRegularMode w z/z^(3/2:ℝ)=deriv (modeProfile 1) (w*z^2)/2 := by
  unfold bfRegularMode bfLift bfRegularLog;rw[bulkArg hz];field_simp[(rpow_pos_of_pos hz (3/2)).ne']

/-- The canonical momentum conjugate to the ordinary (power) trace at the
BF endpoint actually returns the *log-source coefficient* in this chart. -/
theorem bf_nonzero_momentum_exact {w z:ℝ}(hw:0<w)(hz:0<z):
    subtractedRadialResponse (3/2) (bfRegularMode w) z = modeProfile 1 (w*z^2) := by
  have hW:Differentiable ℝ (bfRegularLog w):=fun r=>(We hw r).differentiableAt
  unfold subtractedRadialResponse bfRegularMode
  rw [bfLift_deriv hW hz,bfLift,(We hw (log z)).deriv,bulkArg hz]
  have hp:z^(3/2:ℝ)=z*z^(1/2:ℝ) := by rw[show (3/2:ℝ)=1+(1/2) by norm_num,rpow_add hz,rpow_one]
  rw [hp];field_simp[hz.ne',(rpow_pos_of_pos hz (1/2)).ne'];ring

theorem bf_nonzero_source_trace {w:ℝ}(hw:0<w):
    Tendsto (subtractedRadialResponse (3/2) (bfRegularMode w)) (𝓝[>]0) (𝓝 1) := by
  apply ((modeProfile_boundary zero_lt_one).comp (frequency_cutoff_tendsto hw)).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz using (bf_nonzero_momentum_exact hw hz).symm

/-- Finite partner of the log source, in the unit-scale scheme:
γ + ½ log w. This is derived from the actual slope, not postulated. -/
theorem bf_nonzero_source_partner {w:ℝ}(hw:0<w):
    Tendsto (fun z:ℝ=>bfRegularMode w z/z^(3/2:ℝ)-log z) (𝓝[>]0) (𝓝 (eulerMascheroniConstant+log w/2)) := by
  have H:=((resonant_slope_constant.comp (frequency_cutoff_tendsto hw)).add_const (log w)).div_const 2
  have hc:(2*eulerMascheroniConstant+log w)/2=eulerMascheroniConstant+log w/2 := by ring
  rw [←hc];apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [bf_nonzero_scaled hz]
  change (deriv (modeProfile 1) (w*z^2)-log (w*z^2)+log w)/2=_
  rw [log_mul hw.ne' (sq_pos_of_pos (show 0<z from hz)).ne',log_pow];push_cast;ring

/-- The two-term cutoff chart retains the actual canonical source measurement
at positive z. Changing μ shifts its finite partner by a local −log μ. -/
def bfCanonicalPartner (μ:ℝ)(f:ℝ→ℝ)(z:ℝ):=f z/z^(3/2:ℝ)-log (μ*z)*subtractedRadialResponse (3/2) f z

theorem bf_nonzero_renormalized {w μ:ℝ}(hw:0<w)(hμ:0<μ):
    Tendsto (bfCanonicalPartner μ (bfRegularMode w)) (𝓝[>]0) (𝓝 (eulerMascheroniConstant+log w/2-log μ)) := by
  have harg:=frequency_cutoff_tendsto hw
  have hU: Tendsto (fun z:ℝ=>modeProfile 1 (w*z^2)-1) (𝓝[>]0) (𝓝 0) := by
    simpa only [sub_self,Function.comp_apply] using ((modeProfile_boundary zero_lt_one).comp harg).sub_const 1
  have hErr:=((resonant_profile_log_error.comp harg).sub (hU.mul_const (log w))).div_const 2
  have hErr' : Tendsto (fun z:ℝ=>(modeProfile 1 (w*z^2)-1)*log z) (𝓝[>] 0) (𝓝 0) := by
    simp only [zero_mul,sub_zero,zero_div] at hErr;apply hErr.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    change ((modeProfile 1 (w*z^2)-1)*log (w*z^2)-(modeProfile 1 (w*z^2)-1)*log w)/2=_
    rw [log_mul hw.ne' (sq_pos_of_pos (show 0<z from hz)).ne',log_pow];push_cast;ring
  have H:=((bf_nonzero_source_partner hw).sub hErr').sub (((modeProfile_boundary zero_lt_one).comp harg).const_mul (log μ))
  simp only [sub_zero,mul_one] at H;apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [bfCanonicalPartner,bf_nonzero_momentum_exact hw hz,log_mul hμ.ne' (show 0<z from hz).ne'];dsimp only [Function.comp_apply];ring

/-- Physical field itself decays at the Poincaré interior, not just its
log-radial profile. The elementary 1/b bound suffices. -/
theorem bf_nonzero_interior_decay {w:ℝ}(hw:0<w):
    Tendsto (bfRegularMode w) atTop (𝓝 0) := by
  have H: Tendsto (fun z:ℝ => z^(-(1/2:ℝ))/(2*w)) atTop (𝓝 0) := by
    simpa only [zero_div] using (tendsto_rpow_neg_atTop (show (0:ℝ)<1/2 by norm_num)).div_const (2*w)
  apply squeeze_zero_norm' _ H
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  unfold bfRegularMode bfLift bfRegularLog;rw[bulkArg hz,Real.norm_eq_abs,abs_mul,abs_div,abs_of_pos (rpow_pos_of_pos hz _),abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hi:= (modeProfile_slope_control zero_lt_one (mul_pos hw (sq_pos_of_pos hz))).2
  calc
    _ ≤ z^(3/2:ℝ)*((1/(w*z^2))/2) := by gcongr
    _ = _ := by
      have he : z^(3/2:ℝ)=z^(-(1/2:ℝ))*z^2 := by rw [←rpow_natCast z 2,←rpow_add hz];norm_num
      rw [he];field_simp [hz.ne',hw.ne']

private theorem bounded_two_ends {f:ℝ→ℝ}{l r:ℝ}(hf:Continuous f)(hL:Tendsto f atBot (𝓝 l))(hR:Tendsto f atTop (𝓝 r)) :
    ∃M:ℝ,∀x,f x≤M := by
  obtain ⟨a,ha⟩:=eventually_atBot.mp (hL.eventually_lt_const (lt_add_one l))
  obtain ⟨b,hb⟩:=eventually_atTop.mp (hR.eventually_lt_const (lt_add_one r))
  obtain ⟨C,hC⟩:=(isCompact_Icc (a:=a) (b:=b)).bddAbove_image hf.continuousOn
  refine ⟨max (l+1) (max C (r+1)),fun x=>?_⟩
  by_cases h:x≤a
  · exact (ha x h).le.trans (le_max_left ..)
  by_cases h':b≤x
  · exact (hb x h').le.trans ((le_max_right ..).trans (le_max_right ..))
  · exact (hC (mem_image_of_mem f ⟨(lt_of_not_ge h).le,(lt_of_not_ge h').le⟩)).trans ((le_max_left ..).trans (le_max_right ..))

private theorem convex_bounded_deriv {f:ℝ→ℝ}(hf:Differentiable ℝ f)(hc:ConvexOn ℝ univ f)
    {M:ℝ}(hM:∀t,f t≤M)(r:ℝ) : deriv f r=0 := by
  have ht (y:ℝ) : f r+deriv f r*(y-r)≤f y := by
    rcases lt_trichotomy r y with h|h|h
    · have H:=hc.deriv_le_slope (mem_univ r) (mem_univ y) h (hf r)
      rw[slope_def_field,le_div_iff₀ (sub_pos.mpr h)] at H;linarith
    · subst y;simp
    · have H:=hc.slope_le_deriv (mem_univ y) (mem_univ r) h (hf r)
      rw[slope_def_field,div_le_iff₀ (sub_pos.mpr h)] at H;linarith
  by_contra h
  let y:=r+(M+1-f r)/deriv f r
  have H:=(ht y).trans (hM y)
  have he:deriv f r*(y-r)=M+1-f r := by dsimp[y];field_simp[h];ring
  rw[he] at H;linarith

/-- Liouville uniqueness: a bounded difference of two real BF log profiles
with vanishing interior limit cannot carry a hidden normalizable mode.
No uniqueness boundary condition is inserted into the ODE. -/
theorem bf_log_uniqueness {u v:ℝ→ℝ}{V:ℝ→ℝ}{J b c:ℝ}
    (hu:Differentiable ℝ u)(hv:Differentiable ℝ v)
    (hu':Differentiable ℝ (deriv u))(hv':Differentiable ℝ (deriv v))
    (hV:∀r,0≤V r)(hgu:∀r,deriv (deriv u) r=V r*u r)(hgv:∀r,deriv (deriv v) r=V r*v r)
    (hu0:Tendsto (fun r=>u r-J*r) atBot (𝓝 b))(hv0:Tendsto (fun r=>v r-J*r) atBot (𝓝 c))
    (hui:Tendsto u atTop (𝓝 0))(hvi:Tendsto v atTop (𝓝 0)) : u=v := by
  let d:=fun r=>u r-v r;let F:=fun r=> (d r)^2;let D:=fun r=>deriv u r-deriv v r
  have hd(r:ℝ):HasDerivAt d (D r) r := (hu r).hasDerivAt.sub (hv r).hasDerivAt
  have hd'(r:ℝ):HasDerivAt D (V r*d r) r := by
    apply ((hu' r).hasDerivAt.sub (hv' r).hasDerivAt).congr_deriv;rw [hgu,hgv];unfold d;ring
  have hF(r:ℝ):HasDerivAt F (2*d r*D r) r := by apply ((hd r).pow 2).congr_deriv;norm_num
  have hderiv:deriv F=fun r=>2*d r*D r := funext (fun r=>(hF r).deriv)
  have hF'(r:ℝ):HasDerivAt (deriv F) (2*(D r)^2+2*(V r)*(d r)^2) r := by
    rw [hderiv];apply (((hd r).const_mul 2).mul (hd' r)).congr_deriv;ring
  have hd0:Tendsto d atBot (𝓝 (b-c)) := (hu0.sub hv0).congr (fun r=>by change (u r-J*r)-(v r-J*r)=u r-v r;ring)
  have hdi:Tendsto d atTop (𝓝 0) := by simpa only [sub_self] using hui.sub hvi
  have hfi:Tendsto F atTop (𝓝 0) := by simpa only [zero_pow (by decide:2≠0)] using hdi.pow 2
  have hdf:Differentiable ℝ F := fun r=>(hF r).differentiableAt
  obtain ⟨M,hM⟩:=bounded_two_ends hdf.continuous (hd0.pow 2) hfi
  have hc:ConvexOn ℝ univ F:=convexOn_univ_of_deriv2_nonneg hdf (fun r=>(hF' r).differentiableAt) (fun r=>by
    change 0≤deriv (deriv F) r;rw[(hF' r).deriv];positivity [hV r])
  have hconst (r:ℝ):F r=F 0:=is_const_of_deriv_eq_zero hdf (convex_bounded_deriv hdf hc hM) r 0
  have hz:F 0=0:=tendsto_nhds_unique tendsto_const_nhds (hfi.congr hconst)
  funext r;have H:=hconst r;rw[hz] at H;change (u r-v r)^2=0 at H;nlinarith

/-- Uniqueness of the explicitly constructed regular mode for a unit log
source. Only an unspecified finite UV partner and a vanishing interior
log-profile are assumed of a competitor. The unknown partner is forced. -/
theorem bf_regular_mode_unique {w q b:ℝ}(hw:0<w)(hq:q^2=4*w){u:ℝ→ℝ}
    (hu:Differentiable ℝ u)(hu':Differentiable ℝ (deriv u))
    (hkg:∀ z:ℝ,0<z → radialKG (-(9/4)) q (bfLift u) z=0)
    (h0:Tendsto (fun r=>u r-r) atBot (𝓝 b))(hi:Tendsto u atTop (𝓝 0)) :
    u=bfRegularLog w := by
  let V:=fun r:ℝ=>4*(w*exp (2*r))
  have hU(r:ℝ):deriv (deriv u) r=V r*u r := by
    have H:=hkg (exp r) (exp_pos r)
    rw [radialKG_bfLift _ _ hu hu' (exp_pos r),log_exp] at H
    have h:= (mul_eq_zero.mp H).resolve_left (rpow_pos_of_pos (exp_pos r) _).ne'
    have he: exp (2*r)=(exp r)^2 := by rw[two_mul,exp_add,pow_two]
    unfold V;rw [he,hq] at *;linarith
  have hb:Tendsto (fun r=>bfRegularLog w r-r) atBot (𝓝 (eulerMascheroniConstant+log w/2)) := by
    have hExp:Tendsto exp atBot (𝓝[>] 0):=tendsto_nhdsWithin_iff.mpr ⟨tendsto_exp_atBot,Eventually.of_forall (fun r=>exp_pos r)⟩
    apply ((bf_nonzero_source_partner hw).comp hExp).congr
    intro r;change bfRegularMode w (exp r)/(exp r)^(3/2:ℝ)-log (exp r)=_;rw[bfRegularMode,bfLift,log_exp]
    field_simp[(rpow_pos_of_pos (exp_pos r) (3/2)).ne']
  have hr:Tendsto (bfRegularLog w) atTop (𝓝 0) := by
    have hlim:=(bf_nonzero_interior_decay hw).comp tendsto_exp_atTop
    have den: Tendsto (fun r:ℝ=>(exp r)^(3/2:ℝ)) atTop atTop := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/2)).comp tendsto_exp_atTop
    apply (hlim.div_atTop den).congr
    intro r;change bfRegularMode w (exp r)/(exp r)^(3/2:ℝ)=_;rw[bfRegularMode,bfLift,log_exp];field_simp[(rpow_pos_of_pos (exp_pos r) (3/2)).ne']
  apply bf_log_uniqueness (J:=1) (b:=b) (c:=eulerMascheroniConstant+log w/2) hu (fun r=>(We hw r).differentiableAt) hu' (fun r=>(Wde hw r).differentiableAt)
    (fun r=>show 0≤V r by dsimp[V];positivity) hU (fun r=>(Wde hw r).deriv) _ _ hi hr
  · simpa only [one_mul] using h0
  · simpa only [one_mul] using hb

#print axioms bf_regular_mode_unique
end
end AdS4CFT3.Scalar
