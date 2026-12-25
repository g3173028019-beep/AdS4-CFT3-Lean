import AdS4CFT3.ScalarDictionary
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Actual Robin bulk-to-bulk Green kernel for the conformal AdS₄ scalar,
including the interior delta source with the AdS volume Jacobian. -/
namespace AdS4CFT3.Scalar.BulkRobin
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

/-- UV basis normalized so W(u,p)=−1 with p=e^(−Qz); f is the
outward double-trace coupling: the homogeneous trace is u′(0)=f u(0). -/
def uv (Q f z:ℝ):ℝ:=(profile (-Q) z-profile Q z)/(2*Q)+profile Q z/(Q+f)
def uvPrime (Q f z:ℝ):ℝ:=(Q*profile (-Q) z+Q*profile Q z)/(2*Q)-Q*profile Q z/(Q+f)
def left (Q f w z:ℝ):ℝ:=uv Q f z*profile Q w
def right (Q f w z:ℝ):ℝ:=uv Q f w*profile Q z
def green (Q f z w:ℝ):ℝ:=if z≤w then left Q f w z else right Q f w z
def physicalGreen (Q f z w:ℝ):ℝ:=z*w*green Q f z w
def dirichlet (Q z w:ℝ):ℝ:=(profile Q |z-w|-profile Q (z+w))/(2*Q)

private theorem uv_d (Q f z:ℝ):HasDerivAt (uv Q f) (uvPrime Q f z) z := by
  have H:=(((profile_hasDerivAt (-Q) z).sub (profile_hasDerivAt Q z)).div_const (2*Q)).add ((profile_hasDerivAt Q z).div_const (Q+f))
  apply H.congr_deriv;unfold uvPrime;ring
private theorem uv_dd (Q f z:ℝ):HasDerivAt (uvPrime Q f) (Q^2*uv Q f z) z := by
  have H:=((((profile_hasDerivAt (-Q) z).const_mul Q).add ((profile_hasDerivAt Q z).const_mul Q)).div_const (2*Q)).sub (((profile_hasDerivAt Q z).const_mul Q).div_const (Q+f))
  apply H.congr_deriv;unfold uv;ring
private theorem pair (Q z:ℝ):profile Q z*profile (-Q) z=1:=by unfold profile;rw[←exp_add];convert exp_zero using 2;ring
theorem wronskian {Q:ℝ}(hQ:0<Q)(f z:ℝ):uvPrime Q f z*profile Q z-uv Q f z*(-Q*profile Q z)=1:=by
  unfold uvPrime uv;have hn:2*Q≠0:=by positivity
  calc
    _ = profile Q z*profile (-Q) z := by field_simp [hn] <;> ring
    _ = _ :=pair Q z

private theorem product_profiles (a b z:ℝ):profile a z*profile b z=profile (a+b) z:=by unfold profile;rw[←exp_add];congr 1;ring
private theorem distance_factor (Q z w:ℝ):
    profile Q |z-w|=if z≤w then profile (-Q) z*profile Q w else profile (-Q) w*profile Q z := by
  split_ifs with h
  · unfold profile;rw[abs_of_nonpos (sub_nonpos.mpr h),←exp_add];congr 1;ring
  · unfold profile;rw[abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h)),←exp_add];congr 1;ring
/-- Rank-one Krein resolvent identity with the independently normalized
boundary response 1/(Q+f). In particular this is an interior identity, for
arbitrary radial positions, not just endpoint coefficient bookkeeping. -/
theorem krein_formula (Q f z w:ℝ):
    green Q f z w=dirichlet Q z w+profile Q z*profile Q w/(Q+f) := by
  have hp:profile Q (z+w)=profile Q z*profile Q w:=by unfold profile;rw[←exp_add];congr 1;ring
  unfold green dirichlet;rw[distance_factor,hp];by_cases h:z≤w <;> simp [h,left,right,uv] <;> ring

theorem krein_difference {Q f g:ℝ}(hf:Q+f≠0)(hg:Q+g≠0)(z w:ℝ):
    green Q f z w-green Q g z w=(g-f)*profile Q z*profile Q w/((Q+f)*(Q+g)):=by
  rw[krein_formula,krein_formula];field_simp;ring

theorem boundary_trace {Q w:ℝ}(hQ:0<Q)(hw:0<w)(f:ℝ)(hf:Q+f≠0):
    green Q f 0 w=profile Q w/(Q+f) ∧ deriv (fun z=>green Q f z w) 0=f*green Q f 0 w := by
  have hk:(fun z=>green Q f z w)=ᶠ[𝓝 0] left Q f w:=by filter_upwards [gt_mem_nhds hw] with z hz;simp[green,hz.le]
  have h0:green Q f 0 w=profile Q w/(Q+f):=by simp[green,hw.le,left,uv,profile];ring
  refine ⟨h0,?_⟩;rw[hk.deriv_eq,h0]
  change deriv (fun z=>uv Q f z*profile Q w) 0=_
  rw[((uv_d Q f 0).mul_const (profile Q w)).deriv]
  unfold uvPrime;simp only[profile,mul_zero,exp_zero,mul_one];field_simp;ring

theorem interior_decay {Q:ℝ}(hQ:0<Q)(f w:ℝ):Tendsto (fun z=>green Q f z w) atTop (𝓝 0):=by
  have H:Tendsto (profile Q) atTop (𝓝 0):=Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : -Q<0))
  have hh := H.const_mul (uv Q f w)
  rw[mul_zero] at hh;apply hh.congr';filter_upwards [eventually_gt_atTop w] with z hz;simp[green,not_le.mpr hz,right]

private theorem left_d (Q f w z:ℝ):HasDerivAt (left Q f w) (uvPrime Q f z*profile Q w) z:=(uv_d Q f z).mul_const _
private theorem right_d (Q f w z:ℝ):HasDerivAt (right Q f w) (uv Q f w*(-Q*profile Q z)) z:=(profile_hasDerivAt Q z).const_mul _
private theorem left_dd (Q f w z:ℝ):HasDerivAt (fun z=>uvPrime Q f z*profile Q w) (Q^2*left Q f w z) z:=by
  apply ((uv_dd Q f z).mul_const (profile Q w)).congr_deriv;unfold left;ring
private theorem right_dd (Q f w z:ℝ):HasDerivAt (fun z=>uv Q f w*(-Q*profile Q z)) (Q^2*right Q f w z) z:=by
  apply (((profile_hasDerivAt Q z).const_mul (-Q)).const_mul (uv Q f w)).congr_deriv;unfold right;ring

/-- The actual one-sided first derivatives have unit source jump for −∂². -/
theorem green_jump {Q:ℝ}(hQ:0<Q)(f w:ℝ):
    derivWithin (fun z=>green Q f z w) (Ici w) w-derivWithin (fun z=>green Q f z w) (Iic w) w= -1 := by
  have hl:EqOn (fun z=>green Q f z w) (left Q f w) (Iic w):=fun z hz=>by simp[green,show z≤w from hz]
  have hr:EqOn (fun z=>green Q f z w) (right Q f w) (Ici w):=by
    intro z hz;rcases eq_or_lt_of_le (show w≤z from hz) with rfl|h
    · simp[green,left,right]
    · simp[green,not_le.mpr h]
  have hL:=(left_d Q f w w).hasDerivWithinAt.congr hl (hl (show w∈Iic w from by simp))
  have hR:=(right_d Q f w w).hasDerivWithinAt.congr hr (hr (show w∈Ici w from by simp))
  rw[hL.derivWithin (uniqueDiffWithinAt_Iic _),hR.derivWithin (uniqueDiffWithinAt_Ici _)]
  linear_combination -(wronskian hQ f w)

theorem green_continuous (Q f w:ℝ):Continuous (fun z=>green Q f z w):=by
  change Continuous ((Iic w).piecewise (left Q f w) (right Q f w))
  apply Continuous.piecewise _ (continuous_iff_continuousAt.mpr (fun z=>(left_d Q f w z).continuousAt)) (continuous_iff_continuousAt.mpr (fun z=>(right_d Q f w z).continuousAt))
  intro z hz;rw[frontier_Iic,mem_singleton_iff] at hz;subst z;rfl

def flatOp (Q:ℝ)(h:ℝ→ℝ)(z:ℝ):ℝ:= -(deriv (deriv h) z)+Q^2*h z
private theorem boundaryForm {Q:ℝ}{g g' h:ℝ→ℝ}(hg:∀z,HasDerivAt g (g' z) z)(hg':∀z,HasDerivAt g' (Q^2*g z) z)
    (hh:Differentiable ℝ h)(hh':Differentiable ℝ (deriv h))(z:ℝ):
    HasDerivAt (fun x=>g' x*h x-g x*deriv h x) (g z*flatOp Q h z) z:=by
  apply (((hg' z).mul (hh z).hasDerivAt).sub ((hg z).mul (hh' z).hasDerivAt)).congr_deriv
  unfold flatOp;ring

/-- Actual weak delta identity; h may have nonzero boundary trace and
both UV terms are retained, with C² test h and a vanishing terminal jet. -/
theorem weak_green {Q f w R:ℝ}(hQ:0<Q)(hf:Q+f≠0)(hw:0<w)(hR:w<R)
    (h:ℝ→ℝ)(hh:Differentiable ℝ h)(hh':Differentiable ℝ (deriv h))(h2:Continuous (deriv (deriv h)))
    (hR0:h R=0)(hR1:deriv h R=0):
    (∫z in (0:ℝ)..R,green Q f z w*flatOp Q h z)=h w+green Q f 0 w*(deriv h 0-f*h 0) := by
  let L:=left Q f w;let U:=right Q f w;let L':=fun z=>uvPrime Q f z*profile Q w;let U':=fun z=>uv Q f w*(-Q*profile Q z)
  have hl:=boundaryForm (left_d Q f w) (left_dd Q f w) hh hh'
  have hu:=boundaryForm (right_d Q f w) (right_dd Q f w) hh hh'
  have opC:Continuous (flatOp Q h):=h2.neg.add (continuous_const.mul hh.continuous)
  have gC:Continuous (fun z=>green Q f z w*flatOp Q h z):=(green_continuous Q f w).mul opC
  have hLI: (∫z in (0:ℝ)..w,L z*flatOp Q h z)=(L' w*h w-L w*deriv h w)-(L' 0*h 0-L 0*deriv h 0):=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _=>hl z) (((show Continuous L from continuous_iff_continuousAt.2 (fun z=>(left_d Q f w z).continuousAt)).mul opC).intervalIntegrable _ _)
  have hUI: (∫z in w..R,U z*flatOp Q h z)=(U' R*h R-U R*deriv h R)-(U' w*h w-U w*deriv h w):=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _=>hu z) (((show Continuous U from continuous_iff_continuousAt.2 (fun z=>(right_d Q f w z).continuousAt)).mul opC).intervalIntegrable _ _)
  rw[←intervalIntegral.integral_add_adjacent_intervals (gC.intervalIntegrable 0 w) (gC.intervalIntegrable w R)]
  have leq:(∫z in (0:ℝ)..w,green Q f z w*flatOp Q h z)=∫z in (0:ℝ)..w,L z*flatOp Q h z:=by
    apply intervalIntegral.integral_congr;intro z hz;rw[uIcc_of_le hw.le] at hz;simp only[green,ite_eq_left hz.2,L]
  have ueq:(∫z in w..R,green Q f z w*flatOp Q h z)=∫z in w..R,U z*flatOp Q h z:=by
    apply intervalIntegral.integral_congr;intro z hz;rw[uIcc_of_le hR.le] at hz
    rcases eq_or_lt_of_le hz.1 with rfl|hLt
    · simp[green,left,right,U]
    · simp[green,not_le.mpr hLt,U]
  have w0:L w=U w:=rfl
  have W:L' w-U' w=1:=wronskian hQ f w
  have k0:green Q f 0 w=L 0:=by simp[green,hw.le,L]
  have k1:L' 0=f*L 0:=by
    have H:=(boundary_trace hQ hw f hf).2;rw[k0] at H
    have Hl:(fun z=>green Q f z w)=ᶠ[𝓝 0] L:=by filter_upwards [gt_mem_nhds hw] with z hz;simp[green,hz.le,L]
    rwa[Hl.deriv_eq,(left_d Q f w 0).deriv] at H
  rw[leq,ueq,hLI,hUI,hR0,hR1,k0,k1,w0]
  linear_combination h w*W

/-- The AdS weak equation is normalized against its z⁻⁴ volume element.
With a homogeneous Robin test the answer is literally its value w h(w). -/
theorem physical_weak_green {Q f w R:ℝ}(hQ:0<Q)(hf:Q+f≠0)(hw:0<w)(hR:w<R)
    (h:ℝ→ℝ)(hh:Differentiable ℝ h)(hh':Differentiable ℝ (deriv h))(h2:Continuous (deriv (deriv h)))
    (hR0:h R=0)(hR1:deriv h R=0)(hUV:deriv h 0=f*h 0):
    (∫z in (0:ℝ)..R,physicalGreen Q f z w*(-radialKG (-2) Q (fun t=>t*h t) z)/z^4)=w*h w := by
  have E:(∫z in (0:ℝ)..R,physicalGreen Q f z w*(-radialKG (-2) Q (fun t=>t*h t) z)/z^4)=
      ∫z in (0:ℝ)..R,w*(green Q f z w*flatOp Q h z) := by
    apply intervalIntegral.integral_congr_ae;filter_upwards with z hz
    rw[uIoc_of_le (hw.trans hR).le] at hz
    rw[conformal_conjugacy Q z hh (hh' z)];unfold physicalGreen flatOp;field_simp [ne_of_gt hz.1];ring
  rw[E,intervalIntegral.integral_const_mul,weak_green hQ hf hw hR h hh hh' h2 hR0 hR1,hUV];ring

#print axioms krein_formula
#print axioms green_jump
#print axioms physical_weak_green
end
end AdS4CFT3.Scalar.BulkRobin
