import AdS4CFT3.TwistedMicroscopic
/-! # A nonuniform profile with independently computable finite-pair limits
X(q)=q+q² has changing density: its Jacobian supplies log 3 rather than
the homogeneous result. The test uses the same *finite* distinct pairs,
not a postulated continuum integral. -/
noncomputable section
namespace AdS4CFT3.Twisted
open Filter Subgroup MeasureTheory Set
open scoped Topology
def quadraticProfile (q:ℝ):ℝ:=q+q^2
def quadraticSlope (q:ℝ):ℝ:=1+2*q
theorem quadratic_cloud:Cloud quadraticProfile quadraticSlope 1 1:=by
  refine ⟨by norm_num,by norm_num,?_,?_,?_⟩
  · intro q hq;unfold quadraticSlope;linarith [hq.1]
  · intro q hq;constructor
    · intro u hu;unfold quadraticProfile;nlinarith [mul_nonneg hq.1 hu.1,sq_nonneg u]
    · intro u hu;unfold quadraticProfile quadraticSlope
      rw [show q+u+(q+u)^2-(q+q^2)-(1+2*q)*u=u^2 by ring,abs_of_nonneg (sq_nonneg _)];simp
  · unfold quadraticSlope;fun_prop
private theorem integral_weight : (∫q:ℝ in Set.Ico 0 1,1/quadraticSlope q)=Real.log 3 /2:=by
  rw [integral_Ico_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num: (0:ℝ)≤1)]
  have der (q:ℝ)(hq:q∈Set.uIcc 0 1):
      HasDerivAt (fun x:ℝ=>Real.log (1+2*x)/2) (1/quadraticSlope q) q:=by
    rw [Set.uIcc_of_le (by norm_num)] at hq
    have hp:0<1+2*q:=by linarith [hq.1]
    have h:HasDerivAt (fun x:ℝ=>1+2*x) 2 q:=by
      simpa using (hasDerivAt_const_mul (x:=q) (2:ℝ)).const_add 1
    unfold quadraticSlope;convert (h.log hp.ne').div_const 2 using 1;ring
  have hi:ContinuousOn (fun q:ℝ=>1/quadraticSlope q) (Set.uIcc 0 1):=by
    rw [Set.uIcc_of_le (by norm_num)]
    have hq:ContinuousOn quadraticSlope (Set.Icc 0 1):=by unfold quadraticSlope;fun_prop
    exact continuousOn_const.div hq (fun x hx=>by change 1+2*x≠0;linarith [hx.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der (hi.intervalIntegrable (μ:=volume))];norm_num
theorem quadratic_finite_benchmark :
    Tendsto (fun N=>2*microPairs 2 quadraticProfile (fermionPhase Real.sin (fun _=>0) (fun _=>0) (Real.pi/2)) N)
      atTop (𝓝 (Real.pi^3*Real.log 3/32)) ∧
    Tendsto (fun N=>2*microPairs 1 quadraticProfile (fermionPhase Real.cos (fun _=>0) (fun _=>0) (Real.pi/2)) N)
      atTop (𝓝 (-Real.pi^2*Real.log 3/48)):=by
  have hbranch:∀t∈Set.Ico (0:ℝ) 1,0≤(0:ℝ)-0+Real.pi/2 ∧ 0-0+Real.pi/2≤2*Real.pi:=by
    intro _ _;constructor <;>linarith [Real.pi_pos]
  have hlip:∀q r:ℝ,q∈Set.Icc 0 1 → r∈Set.Icc 0 (1-q)→|(0:ℝ)-0|≤0*r:=by simp
  have e:=finite_bethe_bernoulli (u:=fun _=>0) (v:=fun _=>0) quadratic_cloud (L:=0)
    le_rfl continuousOn_const continuousOn_const hlip hbranch
  have F₁:=phase_fields (Δ:=Real.pi/2) Real.continuous_sin Real.abs_sin_le_one Real.abs_sin_sub_sin_le
    le_rfl (u:=fun _=>0) (v:=fun _=>0) continuousOn_const continuousOn_const hlip
  have F₂:=phase_fields (Δ:=Real.pi/2) Real.continuous_cos Real.abs_cos_le_one Real.abs_cos_sub_cos_le
    le_rfl (u:=fun _=>0) (v:=fun _=>0) continuousOn_const continuousOn_const hlip
  have I (a:ℝ):(∫q:ℝ in Set.Ico 0 1,a/quadraticSlope q)=a*(Real.log 3/2):=by
    simp_rw [show ∀q:ℝ,a/quadraticSlope q=a*(1/quadraticSlope q) by intro q;ring]
    rw [integral_const_mul,integral_weight]
  simp only [zero_sub,neg_zero,zero_add] at e
  rw [I,I] at e
  constructor
  · have hz:g 1 Real.pi (Real.pi/2)*(Real.log 3/2)=Real.pi^3*Real.log 3/32:=by unfold g;ring
    rw [←hz];apply e.1.congr';filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    rw [micro_eq_empirical quadratic_cloud F₁ hN (by decide:0<2)]
  · have hz:gp 1 Real.pi (Real.pi/2)*(Real.log 3/2)= -Real.pi^2*Real.log 3/48:=by unfold gp;ring
    rw [←hz];apply e.2.congr';filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    rw [micro_eq_empirical quadratic_cloud F₂ hN (by decide:0<1)]
#print axioms quadratic_finite_benchmark
end AdS4CFT3.Twisted

