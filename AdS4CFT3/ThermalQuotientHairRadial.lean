import AdS4CFT3.ThermalQuotientImplicitHair

/-! Reconstruct the physical scalar with genuine two-sided regular jets
at the horizon, its exact prescribed logarithmic source, its finite UV
coefficient and its bulk Wronskian derivative from a Banach KG load. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

def qHExt (s:ℝ)(z:QProfile)(u:ℝ):ℝ:=1+s*qWG (qEvaluate (qPSolve z)) qUnit u
def qHairH (a:ℝ)(z:QProfile)(u:ℝ):ℝ:=a*qHExt (a^2) z u
def qHairP (a:ℝ)(z:QProfile)(u:ℝ):ℝ:=a^3*qEvaluate (qPSolve z) u
def qHairField (a:ℝ)(z:QProfile):ℝ→ℝ:=qFromRatio (qHairH a z)
lemma qHExt_evaluate (s:ℝ)(y:QSY)(u:QInterval):qHExt s y.1 u=qHSection (s,y) u:=by
  change 1+s*(∫x in (0:ℝ)..(u:ℝ),qWS _ _ x)=1+s*(∫x in (0:ℝ)..(u:ℝ),qGreenSlope qUnit x*qEvaluate (qPSolve y.1) x)
  congr 2;apply intervalIntegral.integral_congr;intro x X
  rw[uIcc_of_le u.2.1] at X;unfold qWS qLoad;rw[qClamp_eq ⟨X.1,X.2.trans u.2.2⟩];ring
lemma qHairH_reg (a:ℝ)(z:QProfile):QSourceRatio (qHairH a z) (qHairP a z):=by
  have P:ContinuousOn (qEvaluate (qPSolve z)) (Icc 0 1):=(qEvaluate_cont _).continuousOn
  have C:ContinuousOn qUnit (Icc 0 1):=continuousOn_const
  refine ⟨continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul (qWG_cont P C))),continuousOn_const.mul P,?_⟩
  intro u U;apply ((((qWG_jet P C U).const_mul (a^2)).const_add 1).const_mul a).congr_deriv
  rw[qWS,qLoad,qClamp_eq (Ioc_subset_Icc_self U),qGreenSlope,qUnit_avg,qHairP];ring
lemma qHairH_zero (a:ℝ)(z:QProfile):qHairH a z 0=a:=by simp[qHairH,qHExt,qWG]
lemma qHairA_evaluate (a:ℝ)(y:QSY)(u:QInterval):qDerivativeRatio (qHairH a y.1) (qHairP a y.1) u=a*qASection (a^2,y) u:=by
  unfold qDerivativeRatio qHairH qHairP;rw[qHExt_evaluate _ y,qEvaluate_apply]
  change _=a*(qHSection (a^2,y) u+a^2*(qSlopeCoeff u*qPSolve y.1 u));unfold qSlopeCoeff;ring
lemma qHairField_trace (a:ℝ)(z:QProfile):
    Tendsto (fun u:ℝ=>qHairField a z u/u^(3/4:ℝ)-a*qLarge u) (𝓝[>]0)
    (𝓝 (a*(3*Real.log 2)+a^3*qEvaluate (qPSolve z) 0)):=by
  have C:=qWG_response (qEvaluate_cont (qPSolve z)).continuousOn (show ContinuousOn qUnit (Icc 0 1) from continuousOn_const)
  have I:(∫x in Ioo (0:ℝ) 1,qUnit x)=1:=by rw[←qTailAvg_zero];exact qUnit_avg _
  rw[I,mul_one] at C
  have H:Tendsto (fun u:ℝ=>qRed u-qLarge u) (𝓝[>]0) (𝓝 (3*Real.log 2)):=by simpa[qLarge,neg_div,sub_neg_eq_add] using qRed_trace
  apply ((H.const_mul a).add (C.const_mul (a^3))).congr';filter_upwards[self_mem_nhdsWithin] with u U
  unfold qHairField qFromRatio qHairH qHExt qStatic;field_simp[(Real.rpow_pos_of_pos (show 0<u from U) (3/4:ℝ)).ne'] <;> ring
def qZTail (z:QProfile)(u:ℝ):ℝ:=∫x in u..1,qZW x*qEvaluate z x
lemma qZTail_jet (z:QProfile){u:ℝ}(U:u∈Ioo (0:ℝ) 1):HasDerivAt (qZTail z) (-(qZW u*qEvaluate z u)) u:=by
  have C:=((qZW_good.mulP z).inner).mono Ioo_subset_Ioc_self
  apply intervalIntegral.integral_hasDerivAt_left (qKernel_restrict (qZW_good.mulP z) U.1.le U.2.le (le_refl _)) _ (C.continuousAt (isOpen_Ioo.mem_nhds U))
  exact ⟨Ioo 0 1,isOpen_Ioo.mem_nhds U,C.aestronglyMeasurable measurableSet_Ioo⟩
lemma qHairW (a:ℝ)(z:QProfile){u:ℝ}(U:u∈Ioc (0:ℝ) 1):
    qWronskian qStatic (qHairField a z) u= -(a^3)*qZTail z u:=by
  let h:=qHairH a z;let p:=qHairP a z
  have H:=qHairH_reg a z;have D:=((qStatic_diff U.1).hasDerivAt.fun_mul (H.jet u U)).deriv
  change deriv (qHairField a z) u=_ at D
  rw[qWronskian,D];unfold qHairField qFromRatio
  have R:qP u*(qStatic u*(deriv qStatic u*h u+qStatic u*(p u/(2*u*qRed u^2)))-qStatic u*h u*deriv qStatic u)=(1-u)*p u/2:=by
    rw[show (qStatic u*(deriv qStatic u*h u+qStatic u*(p u/(2*u*qRed u^2)))-qStatic u*h u*deriv qStatic u)=qStatic u^2*(p u/(2*u*qRed u^2)) by ring,←mul_assoc,qP_mass U.1];field_simp[U.1.ne',(qRed_positive U.1).ne'] <;> ring
  change qP u*(qStatic u*(deriv qStatic u*h u+qStatic u*(p u/(2*u*qRed u^2)))-qStatic u*h u*deriv qStatic u)=_;rw[R]
  have J:=qAvgK_flux (fun x=>qZW x*qEvaluate z x) u
  have S:qEvaluate (qPSolve z) u= -(2:ℝ)*qAvgK (fun x=>qZW x*qEvaluate z x) u:=by
    unfold qEvaluate qPSolve;have E:qClamp u=u:=qClamp_eq (Ioc_subset_Icc_self U);change (-2:ℝ)*qAvgK _ (qClamp u)=_;rw[E];rfl
  unfold p qHairP qZTail;rw[S];linear_combination -(a^3)*J
lemma qHairW_jet (a:ℝ)(z:QProfile){u:ℝ}(U:u∈Ioo (0:ℝ) 1):HasDerivAt (qWronskian qStatic (qHairField a z)) (a^3*(qZW u*qEvaluate z u)) u:=by
  have E:qWronskian qStatic (qHairField a z)=ᶠ[𝓝 u] (fun x=> -(a^3)*qZTail z x):=by filter_upwards[isOpen_Ioo.mem_nhds U] with x X using qHairW a z ⟨X.1,X.2.le⟩
  apply (((qZTail_jet z U).const_mul (-(a^3))).congr_of_eventuallyEq E).congr_deriv;ring
lemma qHairField_diff2 (a:ℝ)(z:QProfile){u:ℝ}(U:u∈Ioo (0:ℝ) 1):DifferentiableAt ℝ (deriv (qHairField a z)) u:=by
  let v:=qHairField a z
  have F:qStatic u≠0:=(qStatic_pos U.1).ne'
  have P:qP u≠0:=(mul_pos (sub_pos.mpr U.2) (Real.rpow_pos_of_pos U.1 (-(1/2):ℝ))).ne'
  have K:deriv v=ᶠ[𝓝 u] fun x=>(qWronskian qStatic v x/qP x+v x*deriv qStatic x)/qStatic x:=by
    filter_upwards[isOpen_Ioo.mem_nhds U] with x X;rw[qWronskian];field_simp[(qStatic_pos X.1).ne',show qP x≠0 from (mul_pos (sub_pos.mpr X.2) (Real.rpow_pos_of_pos X.1 (-(1/2):ℝ))).ne'] <;> ring
  have V:= (qFromRatio_jet (qHairH_reg a z) ⟨U.1,U.2.le⟩).differentiableAt
  exact ((((qHairW_jet a z U).differentiableAt.div (qP_jet U.1).differentiableAt P).add (V.mul (qStatic_diff2 U.1))).div (qStatic_diff U.1) F).congr_of_eventuallyEq K
#print axioms qHairField_trace
#print axioms qHairW_jet
end
end AdS4CFT3.Scalar.Thermal
