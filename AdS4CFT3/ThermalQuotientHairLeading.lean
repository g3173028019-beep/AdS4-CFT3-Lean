import AdS4CFT3.ThermalQuotientHairExterior
/-! Leading weighted coefficients of the actual IFT branch, evaluated at
the conformal boundary as full integrals rather than inferred from the
earlier polynomial approximate solution. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

def qUZero:QInterval:=⟨0,left_mem_Icc.mpr zero_le_one⟩
def qEvUV:QProfile→L[ℝ]ℝ:=ContinuousMap.evalCLM ℝ qUZero
lemma qHSection_zero (y:QSY):qHSection (0,y)=1:=by simp[qHSection]
lemma qASection_zero (y:QSY):qASection (0,y)=1:=by simp[qASection,qHSection_zero]
lemma qEvUV_kernel {w:ℝ→ℝ}(W:QKernelWeight w)(h:QProfile):qEvUV (qKernelCLM true w W h)=∫x in (0:ℝ)..1,w x*qEvaluate h x:=by change qAvgK _ 0=_;simp[qAvgK]
lemma qLSection_zero (γ:ℝ)(y:QSY):qLSection γ (0,y)=qLapse2 γ 1:=by
  rw[qLSection,qASection_zero,one_pow];change 2*γ*(∫x in (0:ℝ)..1,qNormSlope x*(1:ℝ))=_;simp[qLapse2]
lemma qVSection_zero (g γ:ℝ)(y:QSY):qVSection g γ (0,y)= -(9*γ/8)*qStatic 1^2:=by rw[qVSection,qHSection_zero];change γ*(-(9/8)*(qStatic 1*1)^2+g/4*0*(qStatic 1*1)^4)=_;ring
lemma qCSection_zero (g γ:ℝ)(y:QSY):qCSection g γ (0,y)= -(qTemperatureCoeff γ)/2:=by rw[qCSection,qShapeC_zero,qVSection_zero,qLSection_zero];unfold qTemperatureCoeff;ring
lemma qBaseZ_point (g γ:ℝ){u:ℝ}(U:u∈Ioo (0:ℝ) 1):qZW u*qEvaluate (qBaseY g γ).1 u=
    qEffectiveLoad g γ u/2+(-(qTemperatureCoeff γ)/2)*(-(qRed u^2*qShapeBracket u)):=by
  let e:QInterval:=⟨u,Ioo_subset_Icc_self U⟩
  rw[qEvalP_at _ e.2];change qZW u*qZStep g γ (0,0) e=_
  rw[qZStep,qCSection_zero,qHSection_zero,qASection_zero,qMassX,qHSection_zero];simp only[zero_smul,zero_sub,sub_zero,one_pow,mul_one]
  change qZW u*(sqrt u*(g/2*(qQuarticDensity u)-(9/8)*(-(2*γ*(qQuarticDensity u*qSlopeExt u)))+
    ((3-u)*(-(2*γ*(qQuarticDensity u*qSlopeExt u)))*qSlopeExt u+(9*γ/4)*(qQuarticDensity u*qSlopeExt u)-(γ*g/2*0)*(qQuarticDensity u*qStatic u^2*qSlopeExt u)))+
    (-(qTemperatureCoeff γ)/2)*(qPosX u*(9/(16*(1+sqrt u))-(1-u)*qShapeBD u*qSlopeExt u)))=_
  rw[qZW,Real.rpow_neg U.1.le,←Real.sqrt_eq_rpow,qSlopeExt,if_neg U.1.ne'];unfold qPosX qShapeBracket qEffectiveLoad qGravityLoad;field_simp[(Real.sqrt_pos.mpr U.1).ne',show 1+sqrt u≠0 by positivity] <;> ring
lemma qLeading_mass (g γ:ℝ):qEvUV (qBaseY g γ).2=γ*((-(qTemperatureCoeff γ)/2)*qShapeOverlap+g/4*qQuarticOverlap+γ/4*qGravityOverlap):=by
  change qEvUV (qNStep g γ (0,0))=_;unfold qNStep
  rw[qCSection_zero,qHSection_zero,qASection_zero];simp only[one_pow,mul_one,mul_zero,zero_div,zero_smul,zero_add,sub_zero,map_add,map_smul,smul_eq_mul]
  have S:qEvUV (qTSOp 1)=qShapeOverlap:=by rw[qTSOp,qEvUV_kernel];simp[qEvaluate,qShapeOverlap]
  have Q:qEvUV (qTUOp qDP)=qQuarticOverlap:=by
    rw[qTUOp,qEvUV_kernel,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo];apply setIntegral_congr_fun measurableSet_Ioo;intro x X;change qUnit x*qEvaluate qDP x=qQuarticDensity x;rw[qEvalP_at _ (Ioo_subset_Icc_self X)];change 1*qQuarticDensity x=_;ring
  have G:qEvUV (qTUOp ((1-qUP)*qDP*qSP^3))=qGravityOverlap/16:=by
    rw[qTUOp,qEvUV_kernel]
    have E:(∫x in (0:ℝ)..1,qUnit x*qEvaluate ((1-qUP)*qDP*qSP^3) x)=(1/4)*(∫x in (0:ℝ)..1,qGravityMassDensity x):=by
      rw[←intervalIntegral.integral_const_mul];apply intervalIntegral.integral_congr;intro x X;rw[uIcc_of_le zero_le_one] at X;change qUnit x*qEvaluate ((1-qUP)*qDP*qSP^3) x=1/4*qGravityMassDensity x;rw[qEvalP_at _ X];change 1*((1-x)*qQuarticDensity x*qSlopeExt x^3)=_;unfold qGravityMassDensity;ring
    rw[E,gravity_mass_quartic];ring
  rw[S,Q,G];ring
lemma qLeading_source (g γ:ℝ):qEvUV (qPSolve (qBaseY g γ).1)=qCanThirdCoeff g γ:=by
  let z:=(qBaseY g γ).1;let c:= -(qTemperatureCoeff γ)/2;let d:=qEffectiveLoad g γ
  let F:=fun u:ℝ=>(1/2:ℝ)*(∫x in (0:ℝ)..u,d x)+c/2*qShapePrim u
  have T:=qEffective_cont g γ;have I:=T.intervalIntegrable_of_Icc (μ:=volume) zero_le_one
  have D:ContinuousOn (fun u=>∫x in (0:ℝ)..u,d x) (Icc 0 1):=by simpa only[uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval' I (left_mem_uIcc (a:=(0:ℝ)) (b:=1))
  have A:ContinuousOn F (Icc 0 1):=(continuousOn_const.mul D).add (continuousOn_const.mul qShapePrim_cont)
  have J(u:ℝ)(U:u∈Ioo (0:ℝ) 1):HasDerivAt F (qZW u*qEvaluate z u) u:=by
    have X:=T.mono Ioo_subset_Icc_self;have K:HasDerivAt (fun r=>∫x in (0:ℝ)..r,d x) (d u) u:=by
      apply intervalIntegral.integral_hasDerivAt_right (qKernel_restrict ⟨I,T.mono Ioc_subset_Icc_self⟩ (le_refl _) U.1.le U.2.le) _ (X.continuousAt (isOpen_Ioo.mem_nhds U))
      exact ⟨Ioo 0 1,isOpen_Ioo.mem_nhds U,X.aestronglyMeasurable measurableSet_Ioo⟩
    apply ((K.const_mul (1/2)).add ((qShapePrim_jet U).const_mul (c/2))).congr_deriv
    change (1/2)*d u+c/2*(-2*qStatic u*deriv qBDerivFlux u)=_;rw[show qZW u*qEvaluate z u=_ from qBaseZ_point g γ U];linear_combination (-c)*(qShapeLoad_from_KG U)
  have M:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one A J (qZW_good.mulP z).finite
  have E:(∫x in (0:ℝ)..1,d x)=g*qQuarticOverlap+γ*qGravityOverlap:=by rw[intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo];exact qEffective_integral g γ
  have P:qShapePrim 1=2*qShapeOverlap:=by simp[qShapePrim,qShapeSurface,qShapeOverlap]
  have Z:qShapePrim 0=0:=by simp[qShapePrim,qShapeSurface,qShapeB]
  change qEvUV ((-2:ℝ) • qZOp z)=_;rw[map_smul,smul_eq_mul,qZOp,qEvUV_kernel,M];unfold F;rw[E,P,Z];simp only[intervalIntegral.integral_same];unfold c qCanThirdCoeff;ring
#print axioms qLeading_mass
#print axioms qLeading_source
end
end AdS4CFT3.Scalar.Thermal
