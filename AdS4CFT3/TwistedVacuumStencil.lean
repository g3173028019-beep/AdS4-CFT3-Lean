import AdS4CFT3.TwistedVacuumPairMoment
import AdS4CFT3.TwistedVacuumGram
/-! # Sharp finite-cell lower certificate for the real Bethe interaction
Twice integrating the exact positive curvature decomposes the potential
into triangular Gram kernels. The omitted tail is bounded uniformly in
angle and independently of the particle configuration. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Real Set MeasureTheory Filter
open scoped Topology
def tailErr (T:ℝ):ℝ:=maj*(T^2+2*T+2)*Real.exp (-T)
def truncatedMass (T a:ℝ):ℝ:=∫t in (0:ℝ)..T,t^2*pureK t a
private theorem ovCont (s:ℝ){a:ℝ}(ha:angle a):Continuous (fun t=>overlap t s*pureK t a):=by
  apply Continuous.mul _ (pure_cont ha);unfold overlap;fun_prop
theorem curvature_kernel_lower {s T a:ℝ}(s0:0≤s)(T0:0≤T)(ha:angle a):
    (∫t in (0:ℝ)..T,overlap t s*pureK t a)≤potential s a:=by
  rcases le_or_gt s T with st|ts
  · have d(t:ℝ):HasDerivAt (fun t=> -(t-s)*ell t a-potential t a) ((t-s)*pureK t a) t:=by
      apply (((((hasDerivAt_id' t).sub_const s).neg).mul (deriv_ell_s t ha)).sub (potential_s t ha)).congr_deriv;simp only [Pi.neg_apply,Pi.pow_apply];ring
    have c:Continuous (fun t=> (t-s)*pureK t a):=(continuous_id.sub continuous_const).mul (pure_cont ha)
    have eq:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=s) (b:=T) (fun t _=>d t) (c.intervalIntegrable _ _)
    have z:(∫t in (0:ℝ)..s,overlap t s*pureK t a)=0:=by
      calc
        _=∫t in (0:ℝ)..s,(0:ℝ):=by apply intervalIntegral.integral_congr;intro t h;rw [uIcc_of_le s0] at h;dsimp only [overlap];rw [max_eq_right (sub_nonpos.mpr h.2),zero_mul]
        _=0:=by simp
    have w:(∫t in s..T,overlap t s*pureK t a)=∫t in s..T,(t-s)*pureK t a:=by
      apply intervalIntegral.integral_congr;intro t h;rw [uIcc_of_le st] at h;dsimp only [overlap];rw [max_eq_left (sub_nonneg.mpr h.1)]
    rw [←intervalIntegral.integral_add_adjacent_intervals ((ovCont s ha).intervalIntegrable 0 s) ((ovCont s ha).intervalIntegrable s T),z,zero_add,w,eq]
    nlinarith [(potential_bounds T ha).1,mul_nonneg (sub_nonneg.mpr st) (ell_pos T ha).le]
  · have z:(∫t in (0:ℝ)..T,overlap t s*pureK t a)=∫t in (0:ℝ)..T,(0:ℝ):=by
      apply intervalIntegral.integral_congr;intro t h;rw [uIcc_of_le T0] at h;dsimp only [overlap];rw [max_eq_right (sub_nonpos.mpr (h.2.trans ts.le)),zero_mul]
    rw [z,intervalIntegral.integral_zero];exact (potential_bounds s ha).1
theorem truncated_mass_lower {T a:ℝ}(T0:0≤T)(ha:angle a):2*pairMass a-tailErr T≤truncatedMass T a:=by
  have d(t:ℝ):HasDerivAt (fun t=> -t^2*ell t a-2*t*potential t a) (t^2*pureK t a-2*potential t a) t:=by
    apply (((((hasDerivAt_id' t).pow 2).neg).mul (deriv_ell_s t ha)).sub (((hasDerivAt_id' t).const_mul 2).mul (potential_s t ha))).congr_deriv;simp only [Pi.neg_apply,Pi.pow_apply];ring
  have X:Continuous (fun t:ℝ=>t^2*pureK t a):=(continuous_id.pow 2).mul (pure_cont ha)
  have Y:Continuous (fun t:ℝ=>2*potential t a):=continuous_const.mul (potential_cont ha)
  have I:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=T) (fun t _=>d t) ((X.sub Y).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (X.intervalIntegrable _ _) (Y.intervalIntegrable _ _),intervalIntegral.integral_const_mul] at I
  have E:=intervalIntegral.integral_Ioi_sub_Ioi' (potential_int ha 0) (potential_int ha T)
  change pairMass a-(∫t in Ioi T,potential t a)=_ at E
  have tail:(∫t in Ioi T,potential t a)≤maj*Real.exp (-T):=by
    have h:=integral_mono (potential_int ha T) ((integrableOn_exp_neg_Ioi T).const_mul maj) (fun t=>(potential_bounds t ha).2)
    simpa only [integral_const_mul,integral_exp_neg_Ioi] using h
  unfold tailErr truncatedMass
  nlinarith [mul_le_mul_of_nonneg_left (ell_exp_bound T ha) (sq_nonneg T),mul_le_mul_of_nonneg_left (potential_bounds T ha).2 T0]
theorem tailErr_limit:Tendsto tailErr atTop (𝓝 0):=by
  have e:=Real.tendsto_exp_neg_atTop_nhds_zero;have e1:=Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1;have e2:=Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have H:=((e2.add (e1.const_mul 2)).add (e.const_mul 2)).const_mul maj
  simp only [pow_one,mul_zero,add_zero] at H;apply H.congr;intro t;unfold tailErr;ring
#print axioms curvature_kernel_lower
#print axioms truncated_mass_lower
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

