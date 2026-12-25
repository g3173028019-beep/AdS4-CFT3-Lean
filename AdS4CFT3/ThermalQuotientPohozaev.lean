import AdS4CFT3.ThermalQuotientMetricData

/-! A BF endpoint Pohozaev identity. The finite constant 1/4 is the
squared logarithmic UV flux, not a formal boundary subtraction. It turns
the fixed-area temperature shift into a Schwarzschild shape overlap. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

lemma qReduced_gauss {u:ℝ}(U:0<u):u*(1-u)*deriv (deriv qRed) u+(1-2*u)*deriv qRed u-3/16*qRed u=0:=by
  let F:=eulerMode (1/4) (3/4) 0
  have D:deriv qRed=ᶠ[𝓝 u] fun x=>(deriv F x).re/2:=by filter_upwards[Ioi_mem_nhds U] with x X using qRed_deriv_value X
  have J:=(bfEuler_jets (a:=1/4) (b:=3/4) (by norm_num) (by norm_num) U).2.differentiableAt.hasDerivAt
  have E:deriv (deriv qRed) u=(deriv (deriv F) u).re/2:=(D.deriv_eq.trans ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt u J).div_const 2).deriv)
  have R:=congrArg Complex.re (bfEuler_gauss (a:=1/4) (b:=3/4) (by norm_num) (by norm_num) U)
  unfold forwardGauss at R;change ((u:ℂ)*(1-u)*deriv (deriv F) u+(1-(1/4+3/4+1)*(u:ℂ))*deriv F u-1/4* (3/4)*F u).re=0 at R
  rw[E,D.self_of_nhds];change _+(1-2*u)*((deriv F u).re/2)-3/16*((F u).re/2)=0
  norm_num [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im] at R
  linarith

def qPohozaevRaw (u:ℝ):ℝ:=(1-u)*(u*deriv qRed u)^2+(9/16)*u*(qRed u)^2
def qPohozaev (u:ℝ):ℝ:=if u=0 then 1/4 else qPohozaevRaw u
def qShapeWeight (u:ℝ):ℝ:=sqrt u-u
def qShapeDensity (u:ℝ):ℝ:=qShapeWeight u*(deriv qStatic u)^2
def qShapeOverlap:ℝ:=∫u in (0:ℝ)..1,qShapeDensity u

lemma qReduced_kinetic {u:ℝ}(U:0<u):sqrt u*(deriv qStatic u)^2=(3/4*qRed u+u*deriv qRed u)^2:=by
  have F:=((Real.hasDerivAt_rpow_const (p:=(3/4:ℝ)) (Or.inl U.ne')).fun_mul (qRed_diff U).hasDerivAt).deriv
  change deriv qStatic u=_ at F
  have E:u^(1/4:ℝ)*deriv qStatic u=3/4*qRed u+u*deriv qRed u:=by
    rw[F];change u^(1/4:ℝ)*((3/4)*u^(3/4-1:ℝ)*qRed u+u^(3/4:ℝ)*deriv qRed u)=_
    have X:u^(1/4:ℝ)*u^(3/4-1:ℝ)=1:=by rw[←Real.rpow_add U];norm_num
    have Y:u^(1/4:ℝ)*u^(3/4:ℝ)=u:=by rw[←Real.rpow_add U];norm_num
    linear_combination (3/4*qRed u)*X+(deriv qRed u)*Y
  have K:(u^(1/4:ℝ))^2=sqrt u:=by rw[←Real.rpow_mul_natCast U.le,Real.sqrt_eq_rpow];norm_num
  rw[←E,mul_pow,K]

lemma qPohozaev_jet {u:ℝ}(U:0<u):HasDerivAt qPohozaev (sqrt u*(deriv qStatic u)^2) u:=by
  have D:(fun x=>qPohozaev x)=ᶠ[𝓝 u] qPohozaevRaw:=by filter_upwards[Ioi_mem_nhds U] with x X;simp[qPohozaev,(show 0<x from X).ne']
  apply HasDerivAt.congr_of_eventuallyEq _ D
  have X:=hasDerivAt_id u
  have Q:=(qRed_diff U).hasDerivAt;have R:=(qRed_diff2 U).hasDerivAt
  apply ((((hasDerivAt_const u (1:ℝ)).sub X).fun_mul ((X.fun_mul R).pow 2)).add ((X.const_mul (9/16:ℝ)).fun_mul (Q.pow 2))).congr_deriv
  rw[qReduced_kinetic U];simp only[id_eq,mul_one,one_mul,pow_one,Pi.sub_apply,Pi.pow_apply]
  linear_combination (2*u*deriv qRed u)*(qReduced_gauss U)

lemma qPohozaev_cont:ContinuousOn qPohozaev (Icc 0 1):=by
  intro u U;rcases U.1.eq_or_lt with E|P
  · subst u
    have M:Tendsto (fun x:ℝ=>x^(3/4:ℝ)) (𝓝[>]0) (𝓝 0):=by simpa using (Real.continuous_rpow_const (show (0:ℝ)≤3/4 by norm_num)).continuousAt (x:=0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
    have S:Tendsto (fun x:ℝ=>x*(qRed x)^2) (𝓝[>]0) (𝓝 0):=by
      apply (show Tendsto (fun x:ℝ=>x^(3/4:ℝ)*(x^(1/8:ℝ)*qRed x)^2) (𝓝[>]0) (𝓝 0) by simpa using M.mul (qScaled_zero.pow 2)).congr'
      filter_upwards[self_mem_nhdsWithin] with x X
      rw[mul_pow,←mul_assoc,←Real.rpow_mul_natCast (show 0≤x from le_of_lt X),←Real.rpow_add (show 0<x from X)];norm_num
    have Z:Tendsto qPohozaevRaw (𝓝[>]0) (𝓝 (1/4)):=by
      have L:Tendsto (fun x:ℝ=>1-x) (𝓝[>]0) (𝓝 1):=by
        have M:Tendsto (fun x:ℝ=>x) (𝓝[>]0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
        simpa using tendsto_const_nhds.sub M
      convert (L.mul (qRed_flux.pow 2)).add (S.const_mul (9/16:ℝ)) using 1
      · ext x;dsimp[qPohozaevRaw];ring
      · norm_num
    have C:ContinuousWithinAt qPohozaev (Ioi 0) 0:=by
      rw[ContinuousWithinAt,show qPohozaev 0=1/4 by simp[qPohozaev] ]
      apply Z.congr';filter_upwards[self_mem_nhdsWithin] with x X;simp[qPohozaev,(show 0<x from X).ne']
    exact (continuousWithinAt_Ioi_iff_Ici.mp C).mono Icc_subset_Ici_self
  · exact (qPohozaev_jet P).continuousAt.continuousWithinAt
lemma qFullKinetic_integrable:IntervalIntegrable (fun u=>sqrt u*(deriv qStatic u)^2) volume 0 1:=by
  apply intervalIntegral.intervalIntegrable_deriv_of_nonneg (g:=qPohozaev)
  · rw[uIcc_of_le zero_le_one];exact qPohozaev_cont
  · rw[min_eq_left zero_le_one,max_eq_right zero_le_one];intro x X;exact qPohozaev_jet X.1
  · intro x _;positivity
lemma qShape_integrable:IntervalIntegrable qShapeDensity volume 0 1:=by
  apply (qFullKinetic_integrable.sub qNorm_integrable).congr;intro x X;unfold qShapeDensity qShapeWeight qNormSlope;simp only[Pi.sub_apply];ring

theorem shape_temperature_reciprocity (γ:ℝ):qTemperatureCoeff γ=γ*(1+4*qShapeOverlap):=by
  have F:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one qPohozaev_cont (fun x X=>qPohozaev_jet X.1) qFullKinetic_integrable
  have E:qShapeOverlap=(∫x in (0:ℝ)..1,sqrt x*(deriv qStatic x)^2)-(∫x in (0:ℝ)..1,qNormSlope x):=by
    rw[←intervalIntegral.integral_sub qFullKinetic_integrable qNorm_integrable];unfold qShapeOverlap;apply intervalIntegral.integral_congr;intro x _;unfold qShapeDensity qShapeWeight qNormSlope;ring
  rw[E,F];unfold qTemperatureCoeff qLapse2;norm_num[qPohozaev,qPohozaevRaw,qStatic];ring
#print axioms shape_temperature_reciprocity
end
end AdS4CFT3.Scalar.Thermal
