import AdS4CFT3.ThermalQuotientMetricData
import AdS4CFT3.ThermalQuotientVacua

/-! The actual order-α² mass and lapse perturb the scalar equation at
order α³. Eliminating f″ with its geometric KG equation gives an explicit
continuous, strictly positive effective radial source. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

def qGravityLoad (u:ℝ):ℝ:=qQuarticDensity u*(9*qLogSlope u-4*(3-u)*qLogSlope u^2)
def qEffectiveLoad (g γ u:ℝ):ℝ:=g*qQuarticDensity u+γ*qGravityLoad u
def qGravityOverlap:ℝ:=∫u in Ioo (0:ℝ) 1,qGravityLoad u
def qMetricFlux (γ u:ℝ):ℝ:=2*u*qMass2 γ u*deriv qStatic u
lemma qSlope_cont_pos {u:ℝ}(U:0<u):ContinuousAt qLogSlope u:=(continuousAt_id.mul (qStatic_diff2 U).continuousAt).div (qStatic_diff U).continuousAt (qStatic_pos U).ne'
lemma qGravityLoad_pos {u:ℝ}(U:u∈Ioo (0:ℝ) 1):0<qGravityLoad u:=by
  have S:=qLogSlope_bounds U.1;have P:0<qLogSlope u:=by linarith [S.1]
  have B:=mul_le_mul_of_nonneg_left S.2 (by linarith [U.2]:0≤3-u)
  unfold qGravityLoad;apply mul_pos (qD_positive U)
  rw[show 9*qLogSlope u-4*(3-u)*qLogSlope u^2=qLogSlope u*(9-4*((3-u)*qLogSlope u)) by ring];apply mul_pos P;linarith [U.1]
lemma qGravityLoad_cont:ContinuousOn qGravityLoad (Icc 0 1):=by
  intro u U;rcases U.1.eq_or_lt with E|P
  · subst u
    have L:Tendsto qQuarticDensity (𝓝[>]0) (𝓝 0):=by
      have C:=qQuartic_cont 0 (left_mem_Icc.mpr zero_le_one);rw[ContinuousWithinAt,nhdsWithin_Icc_eq_nhdsGE zero_lt_one] at C
      simpa[qQuarticDensity] using C.mono_left (nhdsWithin_mono (0:ℝ) Ioi_subset_Ici_self)
    have D:Tendsto (fun u:ℝ=>3-u) (𝓝[>]0) (𝓝 3):=by simpa using (continuous_const.sub continuous_id).continuousAt (x:=(0:ℝ)) |>.continuousWithinAt.tendsto (s:=Ioi 0) (f:=fun u:ℝ=>3-u)
    have V:=L.mul ((qSlope_limit.const_mul 9).sub ((D.const_mul 4).mul (qSlope_limit.pow 2)))
    have Z:ContinuousWithinAt qGravityLoad (Ioi 0) 0:=by
      rw[ContinuousWithinAt,show qGravityLoad 0=0 by norm_num[qGravityLoad,qQuarticDensity] ]
      change Tendsto (fun u=>qQuarticDensity u*(9*qLogSlope u-4*(3-u)*qLogSlope u^2)) _ _;simpa only [zero_mul,Pi.mul_apply,Pi.sub_apply] using V
    exact (continuousWithinAt_Ioi_iff_Ici.mp Z).mono Icc_subset_Ici_self
  · exact (qQuartic_cont u U).mul (((continuousAt_const.mul (qSlope_cont_pos P)).sub ((continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).mul ((qSlope_cont_pos P).pow 2))).continuousWithinAt)
lemma qEffective_cont (g γ:ℝ):ContinuousOn (qEffectiveLoad g γ) (Icc 0 1):=(continuousOn_const.mul qQuartic_cont).add (continuousOn_const.mul qGravityLoad_cont)
lemma qGravityOverlap_pos:0<qGravityOverlap:=by
  apply (setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_mem (μ:=volume) measurableSet_Ioo |>.mono fun u U=>(qGravityLoad_pos U).le) (qGravityLoad_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)).mpr
  apply lt_of_lt_of_le (show 0<volume (Ioo (0:ℝ) 1) by simp[Real.volume_Ioo]) (measure_mono ?_);exact fun u U=>⟨(qGravityLoad_pos U).ne',U⟩
lemma qPD_combination {u:ℝ}(U:0<u):qP u-u*deriv qP u=(3-u)/2*u^2*u^(-(5/2):ℝ):=by
  obtain ⟨P,N,_⟩:=qRadialFactors U;rw[(qP_jet U).deriv,P,N,Real.rpow_neg U.le,←Real.sqrt_eq_rpow,Real.rpow_neg U.le,show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add U,Real.rpow_one,←Real.sqrt_eq_rpow];field_simp[U.ne',(Real.sqrt_pos.mpr U).ne'];ring
theorem gravity_source_from_metric (γ:ℝ){u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    2*qStatic u*(deriv (qMetricFlux γ) u+deriv (qLapse2 γ) u*qP u*deriv qStatic u)=γ*qGravityLoad u:=by
  let f:=qStatic u;let d:=deriv qStatic u;let dd:=deriv (deriv qStatic) u;let P:=qP u;let Pd:=deriv qP u;let s:=u^(-(5/2):ℝ)
  have O:P*dd+Pd*d= -(9/16)*s*f:=by
    have B:=((qP_jet U.1).differentiableAt.hasDerivAt.fun_mul (qStatic_diff2 U.1).hasDerivAt).deriv
    have A:=(qPdiv_static U).deriv;unfold P dd Pd d s f;linear_combination A-B
  have J:=((((hasDerivAt_id u).const_mul 2).fun_mul (qMass_jet γ U)).fun_mul (qStatic_diff2 U.1).hasDerivAt).deriv
  change deriv (qMetricFlux γ) u=_ at J
  rw[J,(qLapse_jet γ ⟨U.1,U.2.le⟩).deriv]
  unfold qNormSlope qMass2 qMassLoad;simp only[mul_one,id_eq];change 2*f*((2*(-γ*(P*d)*f)+2*u*(-(γ*(P*d^2-(9/16)*s*f^2))))*d+2*u*(-γ*(P*d)*f)*dd+2*γ*(u*d^2)*P*d)=_
  calc
    _=γ*((9/2)*u*s*f^3*d-4*(P-u*Pd)*f^2*d^2):=by linear_combination (-4*γ*u*f^2*d)*O
    _=_:=by
      change _=γ*(qQuarticDensity u*(9*(u*d/f)-4*(3-u)*(u*d/f)^2))
      have N:f≠0:=(qStatic_pos U.1).ne';have E:P-u*Pd=(3-u)/2*u^2*s:=qPD_combination U.1
      rw[E,qQuartic_weight U.1];change _=γ*((1/2*s*f^4)*_);field_simp[N] <;> ring
lemma qEffective_integral (g γ:ℝ):(∫u in Ioo (0:ℝ) 1,qEffectiveLoad g γ u)=g*qQuarticOverlap+γ*qGravityOverlap:=by
  unfold qEffectiveLoad qQuarticOverlap qGravityOverlap;rw[integral_add (qQuartic_integrable.const_mul g) ((qGravityLoad_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul γ),integral_const_mul,integral_const_mul]
#print axioms gravity_source_from_metric
#print axioms qGravityOverlap_pos
end
end AdS4CFT3.Scalar.Thermal
