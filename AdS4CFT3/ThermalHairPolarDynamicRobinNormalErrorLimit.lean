import AdS4CFT3.ThermalHairPolarDynamicRobinScaledNormal
import AdS4CFT3.ThermalHairPolarDynamicPhysicalUVRates

/-!
# Log-weighted vanishing of the physical Robin scalar normal errors

The real Robin mode has nonzero log source alpha, so we control
one additional logarithm over each geometric and finite-hair
correction in the scaled normal. The P² Darboux correction is
controlled by the square of the stronger background BF rate;
the other three errors each have a log/sqrt(r) factor and
finite metric/area traces. This justifies the actual complex
scalar Robin boundary flux, not merely its bare probe limit.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex Real
open scoped Topology

theorem real_tendsto_asComplex {α:Type*} {f:α→ℝ} {L:Filter α} {x:ℝ}
    (H:Tendsto f L (𝓝 x)):
    Tendsto (fun t=>(f t:ℂ)) L (𝓝 (x:ℂ)):=Complex.continuous_ofReal.continuousAt.tendsto.comp H

def scalarKFactor (q:Data):ℝ:= -4*q.gamma^2*q.F/T q

theorem robin_normal_error_coefficients {g l:ℝ} {x:ℝ → Coordinates}
    (l2:l+2≠0) (X:Tendsto x atTop (𝓝 (uvOrigin l))):
    let q:=fun r=>fromCoordinates g l (x r)
    let q0:=fromCoordinates g l (uvOrigin l)
    Tendsto (fun r=>scalarKFactor (q r)*(q r).F) atTop (𝓝 (scalarKFactor q0*q0.F)) ∧
    Tendsto (fun r=>Kform (q r)*2*(q r).P/(q r).L) atTop (𝓝 (Kform q0*2*q0.P/q0.L)) ∧
    Tendsto (fun r=>Dhat (q r)) atTop (𝓝 (Dhat q0)) ∧
    Tendsto (fun r=>3*(q r).gamma*(q r).F*(q r).P) atTop (𝓝 (3*q0.gamma*q0.F*q0.P)):=by
  let q:ℝ→Data:=fun r=>fromCoordinates g l (x r)
  let q0:=fromCoordinates g l (uvOrigin l)
  have J:=tendsto_pi_nhds.mp X
  have d:Tendsto (fun r=>(q r).d) atTop (𝓝 q0.d):=J 0
  have F:Tendsto (fun r=>(q r).F) atTop (𝓝 q0.F):=J 1
  have L:Tendsto (fun r=>(q r).L) atTop (𝓝 q0.L):=J 2
  have P:Tendsto (fun r=>(q r).P) atTop (𝓝 q0.P):=J 3
  have Q:Tendsto (fun r=>(q r).Q) atTop (𝓝 q0.Q):=J 4
  have Rho:Tendsto (fun r=>(q r).rho) atTop (𝓝 q0.rho):=J 5
  have t:Tendsto (fun r=>T (q r)) atTop (𝓝 (T q0)):=L.add ((F.const_mul (2*g)).mul (P.pow 2))
  have E':Tendsto (fun r=>E (q r)) atTop (𝓝 (E q0)):=L.sub (d.mul_const l)
  have tn:T q0≠0:=by simpa [q0,uvOrigin,fromCoordinates,T] using l2
  have ln:q0.L≠0:=by simpa [q0,uvOrigin,fromCoordinates] using l2
  have K:Tendsto (fun r=>Kform (q r)) atTop (𝓝 (Kform q0)):=(L.const_mul (2*g)).div t tn
  have k:Tendsto (fun r=>scalarKFactor (q r)) atTop (𝓝 (scalarKFactor q0)):=
    (F.const_mul (-4*g^2)).div t tn
  have p0:Tendsto (fun r=>(q r).P) atTop (𝓝 0):=by simpa [q0,fromCoordinates,uvOrigin] using P
  have q'0:Tendsto (fun r=>(q r).Q) atTop (𝓝 0):=by simpa [q0,fromCoordinates,uvOrigin] using Q
  have Dload':Tendsto (fun r=>Dload (q r)) atTop (𝓝 0):=by
    have a:=(p0.mul L).mul ((F.const_mul 4).add (E'.mul Rho))
    have b:=(((d.const_mul (l+2)).mul p0).mul F)
    have c:=(q'0.mul d).mul L
    apply (show Tendsto (fun r=>(q r).P*(q r).L*(4*(q r).F+E (q r)*(q r).rho)-
      (l+2)*(q r).d*(q r).P*(q r).F-(q r).Q*(q r).d*(q r).L) atTop (𝓝 0) by
        simpa only [zero_mul,mul_zero,sub_zero] using (a.sub b).sub c).congr'
    filter_upwards with r
    unfold Dload
    change _=(q r).P*(q r).L*(4*(q r).F+E (q r)*(q r).rho)-(q r).d*(l+2)*(q r).P*(q r).F-(q r).Q*(q r).d*(q r).L
    ring
  have D0:Tendsto (fun r=>Dhat (q r)) atTop (𝓝 0):=by
    apply (show Tendsto (fun r=> -2*g*Dload (q r)/T (q r)) atTop (𝓝 0) by
      convert (Dload'.const_mul (-2*g)).div t tn using 1 <;> first | rfl | norm_num).congr'
    filter_upwards with r
    unfold Dhat Dload
    change _= -2*g*( (q r).P*(q r).L*(4*(q r).F+E (q r)*(q r).rho)-(q r).d*(l+2)*(q r).P*(q r).F-(q r).Q*(q r).d*(q r).L)/T (q r)
    rfl
  have eq:Dhat q0=0:=by simp [Dhat,q0,fromCoordinates,uvOrigin]
  have D:Tendsto (fun r=>Dhat (q r)) atTop (𝓝 (Dhat q0)):=by rw [eq];exact D0
  exact ⟨k.mul F,((K.mul_const 2).mul P).div L ln,D,(F.const_mul (3*g)).mul P⟩

theorem normal_trace_over_log {μ:ℝ} {α:ℂ} {N:ℝ→ℂ}
    (mp:0<μ) (H:Tendsto (fun r=>(Real.log (r/μ):ℂ)*(N r-α)) atTop (𝓝 0)):
    Tendsto (fun r=>N r/(Real.log (r/μ):ℂ)) atTop (𝓝 0):=by
  have L:Tendsto (fun r:ℝ=>Real.log (r/μ)) atTop atTop:=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const mp)
  have I:Tendsto (fun r:ℝ=>(Real.log (r/μ):ℂ)⁻¹) atTop (𝓝 0):=by
    simpa [Function.comp_def,Complex.ofReal_inv] using
      real_tendsto_asComplex (tendsto_inv_atTop_zero.comp L)
  have n:Tendsto (fun r=>N r) atTop (𝓝 α):=by
    apply (show Tendsto (fun r=>(Real.log (r/μ):ℂ)*(N r-α)*(Real.log (r/μ):ℂ)⁻¹+α) atTop
      (𝓝 α) by simpa only [zero_mul,zero_add] using (H.mul I).add_const α).congr'
    filter_upwards [L.eventually (eventually_ne_atTop (0:ℝ))] with r h
    field_simp [Complex.ofReal_ne_zero.mpr h] <;> ring
  simpa only [div_eq_mul_inv,mul_zero] using n.mul I

set_option maxHeartbeats 400000 in
theorem physical_robin_normal_error_log_zero {g l μ:ℝ} {x:ℝ → Coordinates}
    {u:ℝ→Quad} {α β X0 C0 z:ℂ}
    (l2:l+2≠0) (mp:0<μ) (X:Tendsto x atTop (𝓝 (uvOrigin l)))
    (bg:Tendsto (fun r=>r^(3/8:ℝ)*(x r 3)) atTop (𝓝 0))
    (src:Tendsto (fun r=>rawBFValue (fromCoordinates g l (x r)) r (u r)-
      (Real.log (r/μ):ℂ)*α) atTop (𝓝 β))
    (normal:Tendsto (fun r=>(Real.log (r/μ):ℂ)*
      (rawBFNormal (fromCoordinates g l (x r)) r (u r)-α)) atTop (𝓝 0))
    (grav:Tendsto (fun r=>(u r).grav) atTop (𝓝 X0))
    (area:Tendsto (fun r:ℝ=>(r:ℂ)*(u r).area) atTop (𝓝 C0)):
    Tendsto (fun r=>(Real.log (r/μ):ℂ)*
      scalarRobinNormalError (fromCoordinates g l (x r)) r z (u r)) atTop (𝓝 0):=by
  let q:ℝ→Data:=fun r=>fromCoordinates g l (x r)
  let q0:=fromCoordinates g l (uvOrigin l)
  let Y:=fun r=>rawBFValue (q r) r (u r)
  let N:=fun r=>rawBFNormal (q r) r (u r)
  obtain ⟨A,B,C,D⟩:=robin_normal_error_coefficients (g:=g) l2 X
  have a:=real_tendsto_asComplex A
  have b:=real_tendsto_asComplex B
  have c:=real_tendsto_asComplex C
  have d:=real_tendsto_asComplex D
  have pLog:=real_tendsto_asComplex (background_BF_log_product mp bg)
  have yLog:=BF_weighted_value_over_log mp src
  have nLog:=normal_trace_over_log mp normal
  have mix:Tendsto (fun r=>N r/(Real.log (r/μ):ℂ)-(3/2)*Y r/(Real.log (r/μ):ℂ)) atTop
      (𝓝 (-(3/2)*α)):=by
    apply (show Tendsto (fun r=>N r/(Real.log (r/μ):ℂ)-(3/2)*(Y r/(Real.log (r/μ):ℂ))) atTop
      (𝓝 (-(3/2)*α)) by simpa only [zero_sub,neg_mul] using nLog.sub (yLog.const_mul (3/2:ℂ))).congr'
    filter_upwards with r;ring
  have logroot:Tendsto (fun r=>(Real.log (r/μ):ℂ)*(Real.sqrt r:ℂ)⁻¹) atTop (𝓝 0):=by
    have J:=real_tendsto_asComplex (shifted_log_small_power mp (show (0:ℝ)<1/2 by norm_num))
    apply J.congr'
    filter_upwards with r
    rw [Real.sqrt_eq_rpow,Complex.ofReal_div,div_eq_mul_inv]
  have term1:Tendsto (fun r=>(scalarKFactor (q r)*(q r).F:ℝ)*
      ((x r 3*Real.log (r/μ):ℝ):ℂ)^2*
      (N r/(Real.log (r/μ):ℂ)-(3/2)*Y r/(Real.log (r/μ):ℂ))) atTop (𝓝 0):=by
    simpa only [Complex.ofReal_zero,zero_pow (by norm_num:2≠0),mul_zero,zero_mul] using (a.mul (pLog.pow 2)).mul mix
  have term2:Tendsto (fun r=>(Kform (q r)*2*(q r).P/(q r).L:ℝ)*z^2*
      ((Real.log (r/μ):ℂ)*(Real.sqrt r:ℂ)⁻¹)*(u r).grav) atTop (𝓝 0):=by
    simpa only [mul_zero,zero_mul] using ((b.mul_const (z^2)).mul logroot).mul grav
  have term3:Tendsto (fun r=>(Dhat (q r):ℂ)*
      ((Real.log (r/μ):ℂ)*(Real.sqrt r:ℂ)⁻¹)*((r:ℂ)*(u r).area)) atTop (𝓝 0):=by
    simpa only [mul_zero,zero_mul] using (c.mul logroot).mul area
  have term4:Tendsto (fun r=>(3*(q r).gamma*(q r).F*(q r).P:ℝ)*
      ((Real.log (r/μ):ℂ)*(Real.sqrt r:ℂ)⁻¹)*((r:ℂ)*(u r).area)) atTop (𝓝 0):=by
    simpa only [mul_zero,zero_mul] using (d.mul logroot).mul area
  have L:Tendsto (fun r:ℝ=>Real.log (r/μ)) atTop atTop:=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const mp)
  apply (show Tendsto (fun r=>(scalarKFactor (q r)*(q r).F:ℝ)*
      ((x r 3*Real.log (r/μ):ℝ):ℂ)^2*(N r/(Real.log (r/μ):ℂ)-(3/2)*Y r/(Real.log (r/μ):ℂ))-
      (Kform (q r)*2*(q r).P/(q r).L:ℝ)*z^2*((Real.log (r/μ):ℂ)*(Real.sqrt r:ℂ)⁻¹)*(u r).grav-
      (Dhat (q r):ℂ)*((Real.log (r/μ):ℂ)*(Real.sqrt r:ℂ)⁻¹)*((r:ℂ)*(u r).area)-
      (3*(q r).gamma*(q r).F*(q r).P:ℝ)*((Real.log (r/μ):ℂ)*(Real.sqrt r:ℂ)⁻¹)*((r:ℂ)*(u r).area))
      atTop (𝓝 0) by simpa only [sub_zero] using ((term1.sub term2).sub term3).sub term4).congr'
  filter_upwards [L.eventually (eventually_ne_atTop (0:ℝ))] with r h
  have hEq:scalarKDeviation (q r)=scalarKFactor (q r)*(x r 3)^2:=by
    unfold scalarKDeviation scalarKFactor;change _= _*(q r).P^2;ring
  unfold scalarRobinNormalError
  rw [hEq]
  change _=(Real.log (r/μ):ℂ)*((scalarKFactor (q r)*(x r 3)^2:ℝ)*(q r).F*
    (N r-(3/2)*Y r)-(Kform (q r):ℂ)*z^2*(2*(q r).P/(q r).L)*(Real.sqrt r:ℂ)⁻¹*(u r).grav-
    (Dhat (q r):ℂ)*((r:ℂ)*(u r).area)*(Real.sqrt r:ℂ)⁻¹-
    (3*(q r).gamma*(q r).F*(q r).P:ℝ)*((r:ℂ)*(u r).area)*(Real.sqrt r:ℂ)⁻¹)
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr h] <;> ring

#print axioms physical_robin_normal_error_log_zero
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
