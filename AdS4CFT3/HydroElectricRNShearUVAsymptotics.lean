import AdS4CFT3.HydroElectricRNShearUVThermalTail
import AdS4CFT3.HydroElectricRNShearUVRampEstimates
import AdS4CFT3.HydroElectricRNShearUVBoundaryValue
/-!
# RN shear response at a large positive Euclidean frequency

In horizon units, the vacuum-subtracted continuum Dirichlet action is
3(1+a)/4 − a/k with an explicit O(k⁻³) remainder and exponentially
small terms. The order k⁻² coefficient vanishes; both the constant
and the signed k⁻¹ coefficient follow from two-sided variational
bounds on the action, not a conjectural trial substitution.
-/
noncomputable section
set_option maxHeartbeats 430000
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV

def remainderBound (k:ℝ):ℝ:=324/k^3+62*Real.exp (-k*b)+450*k^4*Real.exp (-(2*k*b))
def uvCoefficient (a:ℝ):ℝ:=3*(1+a)/4

theorem endpoint_amplitudes {k:ℝ} (kl:1≤k):
    16*(16+2*k^2)*(vac k b)^2≤450*k^4*Real.exp (-(2*k*b)) ∧
    18*(flux k b)^2≤450*k^4*Real.exp (-(2*k*b)) ∧ flux k b*vac k b≤0:=by
  have kp:0<k:=lt_of_lt_of_le zero_lt_one kl;have bp:0<b:=by norm_num [b]
  have exp:(decay k b)^2=Real.exp (-(2*k*b)):=by unfold decay;rw [sq,←Real.exp_add];congr 1;ring
  have A:1+k*b≤(5/4:ℝ)*k:=by unfold b;linarith
  have V:(1+k*b)^2≤((5/4:ℝ)*k)^2:=pow_le_pow_left₀ (by positivity) A 2
  have K:1≤k^2:=by simpa only [one_pow] using pow_le_pow_left₀ (show 0≤(1:ℝ) by norm_num) kl 2
  have W:16+2*k^2≤18*k^2:=by linarith
  have d:0<decay k b:=Real.exp_pos _
  refine ⟨?_,?_,by unfold flux vac;apply mul_nonpos_of_nonpos_of_nonneg <;>first |positivity |exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) d.le) bp.le⟩
  · unfold vac;rw [mul_pow,exp]
    have t:=mul_le_mul W V (sq_nonneg _) (by positivity)
    have c:16*((16+2*k^2)*(1+k*b)^2)≤450*k^4:=by
      calc _≤16*(18*k^2*((5/4:ℝ)*k)^2):=by gcongr
           _=_:=by ring
    linear_combination (norm:=ring) (Real.exp (-(2*k*b)))*c <;>norm_num
  · unfold flux;rw [div_pow,mul_pow,exp]
    let E:=Real.exp (-(2*k*b))
    change 18*((-k^2)^2*E/b^2)≤450*k^4*E
    have h:18*((-k^2)^2*E/b^2)=288*k^4*E:=by unfold b;ring
    rw [h];have e:0≤k^4*E:=by dsimp [E];positivity
    linarith only [e]

theorem true_error_bound {a k:ℝ} (an:0≤a) (hot:a<3) (kl:1≤k):
    |boundaryValue a k-(uvCoefficient a-a/k)|≤remainderBound k:=by
  have kp:0<k:=lt_of_lt_of_le zero_lt_one kl
  have pos:0≤b:=by norm_num [b]
  have T:=integrated_tail an hot kl
  have B:=continuum_bracket an hot kp
  have G:=integrate_gaps an hot kp (δ:=0) le_rfl pos
  have H:=integrated_ramps an hot kl
  have A:=endpoint_amplitudes kl
  have E:=extended_gap (k:=k) an hot
  have g:Continuous (linearTerm a k):=by unfold linearTerm;fun_prop
  have U:(∫x in (0:ℝ)..b,primalError a k x)=(∫x in (0:ℝ)..b,linearTerm a k x)+(∫x in (0:ℝ)..b,upperGap a k x):=
    intervalIntegral.integral_add (g.intervalIntegrable ..) (E.1.intervalIntegrable_of_Icc pos)
  have L:(∫x in (0:ℝ)..b,dualError a k x)=(∫x in (0:ℝ)..b,linearTerm a k x)-(∫x in (0:ℝ)..b,lowerGap a k x):=
    intervalIntegral.integral_sub (g.intervalIntegrable ..) (E.2.intervalIntegrable_of_Icc pos)
  obtain ⟨T₁,T₂⟩:=abs_le.mp T
  unfold remainderBound uvCoefficient;apply abs_le.mpr;constructor <;>
    linarith only [A.1,A.2.1,A.2.2,T₁,T₂,H.1,H.2,G.1,G.2,B.1,B.2,L,U]

theorem damped_power {d:ℝ} (dp:0<d) (n:ℕ):
    Tendsto (fun k:ℝ=>k^n*Real.exp (-k*d)) atTop (𝓝 0):=by
  have X:=Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
  have D:Tendsto (fun k:ℝ=>d*k) atTop atTop:=tendsto_id.const_mul_atTop dp
  have C:=(X.comp D).const_mul ((d^n)⁻¹)
  simp only [mul_zero] at C
  apply C.congr';filter_upwards with k
  change (d^n)⁻¹*((d*k)^n*Real.exp (-(d*k)))=k^n*Real.exp (-k*d)
  rw [mul_pow,show -(d*k)= -k*d by ring];field_simp [dp.ne'] <;>ring

theorem cubic_remainder {a:ℝ} (an:0≤a) (hot:a<3):
    ∀ᶠ k:ℝ in atTop, |boundaryValue a k-(uvCoefficient a-a/k)|≤325/k^3:=by
  have bp:0<b:=by norm_num [b]
  have tb:0<2*b:=by positivity
  have E:=((damped_power bp 3).const_mul 62).add ((damped_power tb 7).const_mul 450)
  simp only [mul_zero,add_zero] at E
  filter_upwards [eventually_ge_atTop (1:ℝ),E.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with k kl h
  have kp:0<k:=lt_of_lt_of_le zero_lt_one kl
  have t:=true_error_bound an hot kl
  apply t.trans
  change 324/k^3+62*Real.exp (-k*b)+450*k^4*Real.exp (-(2*k*b))≤325/k^3
  change 62*(k^3*Real.exp (-k*b))+450*(k^7*Real.exp (-k*(2*b)))<1 at h
  rw [show -k*(2*b)= -(2*k*b) by ring] at h
  let P:=Real.exp (-k*b);let Q:=Real.exp (-(2*k*b))
  change 324/k^3+62*P+450*k^4*Q≤325/k^3
  change 62*(k^3*P)+450*(k^7*Q)<1 at h
  calc _=(324+62*k^3*P+450*k^7*Q)/k^3:=by field_simp [kp.ne'] <;>ring
       _≤325/k^3:=div_le_div_of_nonneg_right (by linarith only [h]) (by positivity)

end AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
