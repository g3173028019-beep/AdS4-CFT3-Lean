import AdS4CFT3.ThermalQuotientHairRadial
/-! The second integral fixed-point equation is the exact Einstein mass
constraint, differentiated in the radial coordinate after local BF
subtraction, with zero horizon datum. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

lemma qEvalP_at (h:QProfile){u:ℝ}(U:u∈Icc (0:ℝ) 1):qEvaluate h u=h ⟨u,U⟩:=qEvaluate_apply h ⟨u,U⟩
def qMassTailP (h:QProfile)(u:ℝ):ℝ:=(1-u)*qEvaluate h u
lemma qMassTail_add (f h:QProfile):qMassTailP (f+h)=qMassTailP f+qMassTailP h:=by funext x;change (1-x)*(qEvaluate f x+qEvaluate h x)=_;unfold qMassTailP;simp;ring
lemma qMassTail_sub (f h:QProfile):qMassTailP (f-h)=qMassTailP f-qMassTailP h:=by funext x;change (1-x)*(qEvaluate f x-qEvaluate h x)=_;unfold qMassTailP;simp;ring
lemma qMassTail_smul (c:ℝ)(f:QProfile):qMassTailP (c • f)=fun x=>c*qMassTailP f x:=by funext x;change (1-x)*(c*qEvaluate f x)=_;unfold qMassTailP;ring
lemma qMassTail_jet {w:ℝ→ℝ}(W:QKernelWeight w)(h:QProfile){u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    HasDerivAt (qMassTailP (qKernelCLM true w W h)) (-(w u*qEvaluate h u)) u:=by
  have C:=(W.mulP h).inner.mono Ioo_subset_Ioc_self
  have D:HasDerivAt (fun r=>∫x in r..1,w x*qEvaluate h x) (-(w u*qEvaluate h u)) u:=by
    apply intervalIntegral.integral_hasDerivAt_left (qKernel_restrict (W.mulP h) U.1.le U.2.le (le_refl _)) _ (C.continuousAt (isOpen_Ioo.mem_nhds U))
    exact ⟨Ioo 0 1,isOpen_Ioo.mem_nhds U,C.aestronglyMeasurable measurableSet_Ioo⟩
  apply D.congr_of_eventuallyEq
  filter_upwards[isOpen_Ioo.mem_nhds U] with x X;rw[qMassTailP,qEvalP_at _ (Ioo_subset_Icc_self X),qKernelCLM_apply];exact qAvgK_flux _ _
def qNIntegrand (g γ:ℝ)(w:QSD)(u:QInterval):ℝ:=
  (γ*w.1/2)*(qGreenSlope qUnit u*((1-(u:ℝ))*qPSolve w.2.1 u^2))+(γ*qCSection g γ w)*(qShapeDensity u*qASection w u^2)+
  (γ*g/4)*(qQuarticDensity u*qHSection w u^4)+(4*γ^2)*((1-(u:ℝ))*qQuarticDensity u*qSlopeExt u^3*qASection w u^2*qHSection w u^2)-
  (2*γ*w.1)*(qNormSlope u*((1-(u:ℝ))*qASection w u^2*w.2.2 u))
lemma qNIntegrand_jet (g γ:ℝ)(w:QSD){u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    HasDerivAt (qMassTailP (qNStep g γ w)) (-(qNIntegrand g γ w ⟨u,Ioo_subset_Icc_self U⟩)) u:=by
  let s:=w.1;let z:=w.2.1;let n:=w.2.2;let A:=qASection w;let H:=qHSection w;let c:=qCSection g γ w
  have D1:=(qMassTail_jet qGW_good ((1-qUP)*qPSolve z^2) U).const_mul (γ*s/2)
  have D2:=(qMassTail_jet qSW_good (A^2) U).const_mul (γ*c)
  have D3:=(qMassTail_jet qUW_good (qDP*H^4) U).const_mul (γ*g/4)
  have D4:=(qMassTail_jet qUW_good ((1-qUP)*qDP*qSP^3*A^2*H^2) U).const_mul (4*γ^2)
  have D5:=(qMassTail_jet qNW_good ((1-qUP)*A^2*n) U).const_mul (2*γ*s)
  rw[qNStep,qMassTail_sub,qMassTail_add,qMassTail_add,qMassTail_add];simp only[qMassTail_smul]
  apply ((((D1.add D2).add D3).add D4).sub D5).congr_deriv
  simp only[qEvalP_at _ (Ioo_subset_Icc_self U)]
  let e:QInterval:=⟨u,Ioo_subset_Icc_self U⟩
  change γ*s/2*(-(qGreenSlope qUnit u*((1-u)*(qPSolve z e)^2)))+γ*c*(-(qShapeDensity u*(A e)^2))+
    γ*g/4*(-(1*(qQuarticDensity u*(H e)^4)))+4*γ^2*(-(1*((1-u)*qQuarticDensity u*qSlopeExt u^3*(A e)^2*(H e)^2)))-
    2*γ*s*(-(qNormSlope u*((1-u)*(A e)^2*n e)))=_
  unfold qNIntegrand;ring
lemma qNIntegrand_exact (g γ a:ℝ)(y:QSY)(u:QInterval):
    let w:QSD:=(a^2,y);let h:=qHairH a y.1;let p:=qHairP a y.1
    a^4*qNIntegrand g γ w u=γ*qRemLocal g γ (a^2*qCSection g γ w) h p u-
      2*γ*qNormSlope u*qDerivativeRatio h p u^2*(a^4*((1-(u:ℝ))*y.2 u)):=by
  dsimp only;rw[qRemLocal,qHairA_evaluate a y u];unfold qHairP qHairH;rw[qEvaluate_apply,qHExt_evaluate _ y]
  unfold qNIntegrand;ring
lemma qNIsMassFlux (g γ a:ℝ){y:QSY}(Y:y=qCombinedStep g γ (a^2,y)){u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    let h:=qHairH a y.1;let p:=qHairP a y.1;let t:=a^2*qCSection g γ (a^2,y)
    HasDerivAt (fun x=>Real.exp (-(qSolvedLapse γ (qHairField a y.1) x))*(a^4*qMassTailP y.2 x)) ((-γ)*qRemWeight g γ t h p u) u:=by
  dsimp only;have R:=qHairH_reg a y.1;have V:=qFromRatio_seed R
  have K:y.2=qNStep g γ (a^2,y):=congrArg Prod.snd Y
  have D:=qNIntegrand_jet g γ (a^2,y) U;rw[←K] at D
  apply ((qSolvedLapse_jet V γ U).neg.exp.fun_mul (D.const_mul (a^4))).congr_deriv
  let e:QInterval:=⟨u,Ioo_subset_Icc_self U⟩
  have Z:=qNIntegrand_exact g γ a y e
  have N:qSeedNorm (qHairField a y.1) u=qNormSlope u*qDerivativeRatio (qHairH a y.1) (qHairP a y.1) u^2:=by rw[qHairField,qSeedNorm,qNormSlope,(qFromRatio_jet R ⟨U.1,U.2.le⟩).deriv];ring
  simp only[Pi.neg_apply];unfold qRemWeight;change _=(-γ)*(Real.exp (-(qSolvedLapse γ (qHairField a y.1) u))*_)
  rw[show qSeedNorm (qFromRatio (qHairH a y.1)) u=_ from N,qMassTailP,qEvalP_at _ e.2];unfold qHairField;dsimp only at Z;linear_combination -(Real.exp (-(qSolvedLapse γ (qFromRatio (qHairH a y.1)) u)))*Z
#print axioms qNIsMassFlux
end
end AdS4CFT3.Scalar.Thermal
