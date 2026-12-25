import AdS4CFT3.ThermalQuotientCanonicalClosure

/-! An analytic lower bound, not a decimal evaluation, settles the sign
of the canonical cubic Robin coefficient even for pure backreaction g=0.
The positive ensemble correction cannot reverse the bifurcation tangent. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

lemma qRed_antitone:AntitoneOn qRed (Ioi (0:ℝ)):=by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
  · exact fun x X=>(qRed_cont X).continuousWithinAt
  · rw[isOpen_Ioi.interior_eq];exact fun x X=>(qRed_diff X).differentiableWithinAt
  · rw[isOpen_Ioi.interior_eq];intro x X;exact nonpos_of_mul_nonpos_right (qRed_d_bound X).2 (show 0<x from X)
lemma qGrav_integrand_floor {u:ℝ}(U:u∈Ioo (0:ℝ) 1):(9/8)*qStatic 1^4*u^(3/2:ℝ)≤qGravityLoad u:=by
  let s:=qLogSlope u
  obtain ⟨L,H⟩:=qLogSlope_bounds U.1
  have B:0≤4*(3-u)*s-3*u:=by unfold s;nlinarith[mul_nonneg (show 0≤3-u by linarith[U.2]) (sub_nonneg.mpr L),U.2]
  have A:9/4*u≤9*s-4*(3-u)*s^2:=by nlinarith[mul_nonneg (sub_nonneg.mpr H) B]
  have F:qStatic 1=qRed 1:=by simp[qStatic]
  have R:qRed 1^4≤qRed u^4:=pow_le_pow_left₀ (qRed_positive zero_lt_one).le (qRed_antitone (show u∈Ioi (0:ℝ) from U.1) (show (1:ℝ)∈Ioi (0:ℝ) from (zero_lt_one: (0:ℝ)<1)) U.2.le) 4
  have D:qQuarticDensity u=(1/2)*u^(1/2:ℝ)*qRed u^4:=by unfold qQuarticDensity;rw[mul_pow,←Real.rpow_mul_natCast U.1.le];norm_num;ring
  have E:u^(3/2:ℝ)=u^(1/2:ℝ)*u:=by rw[←Real.rpow_add_one U.1.ne'];norm_num
  rw[qGravityLoad,D,F,E];change _≤(1/2*u^(1/2:ℝ)*qRed u^4)*(9*s-4*(3-u)*s^2)
  calc _=(1/2*u^(1/2:ℝ))*((9/4)*u*qRed 1^4):=by ring
       _≤(1/2*u^(1/2:ℝ))*((9/4)*u*qRed u^4):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left R (by positivity[U.1])) (by positivity[U.1])
       _≤_:=by nlinarith[mul_le_mul_of_nonneg_left A (show 0≤1/2*u^(1/2:ℝ)*qRed u^4 by positivity[U.1])]
theorem gravitational_overlap_floor:(9/20)*qStatic 1^4≤qGravityOverlap:=by
  have F:Continuous (fun u:ℝ=>(9/8)*qStatic 1^4*u^(3/2:ℝ)):=continuous_const.mul (Real.continuous_rpow_const (by norm_num))
  have A:=intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (F.intervalIntegrable (μ:=volume) 0 1) (qGravityLoad_cont.intervalIntegrable_of_Icc zero_le_one) (fun u U=>qGrav_integrand_floor U)
  rw[intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by norm_num:(-1:ℝ)<3/2))] at A
  unfold qGravityOverlap;rw[intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at A;norm_num at A;linarith
theorem canonical_gravity_gap:(19/320)*qStatic 1^4≤qGravityOverlap-(1+4*qShapeOverlap)^2/4:=by
  have H:=fixed_area_temperature_bounds (γ:=1) zero_lt_one;rw[shape_temperature_reciprocity] at H
  obtain ⟨A,B⟩:=H;norm_num at A B
  have P:0≤1+4*qShapeOverlap:=by nlinarith [sq_nonneg (qStatic 1)]
  have D:(1+4*qShapeOverlap)^2≤((5/4)*qStatic 1^2)^2:=pow_le_pow_left₀ P (by linarith[B]) 2
  nlinarith[gravitational_overlap_floor,D]
theorem canonical_robin_strictly_decreasing {g γ:ℝ}(G:0≤g)(Y:0<γ)(μ:ℝ):deriv (qCanRobin μ g γ) 0<0:=by
  rw[(canonical_robin_jet μ g γ).deriv]
  have S:=qStatic_pos zero_lt_one;have B:0<qGravityOverlap-(1+4*qShapeOverlap)^2/4:=lt_of_lt_of_le (by positivity) canonical_gravity_gap
  nlinarith [mul_pos Y B,mul_nonneg G qQuartic_positive.le]
#print axioms canonical_gravity_gap
#print axioms canonical_robin_strictly_decreasing
end
end AdS4CFT3.Scalar.Thermal
