import AdS4CFT3.ThermalQuotientFreeRadiusMap
/-! The freely varied radius changes only one term in the actual area
constraint. Integrating it reconstructs the physical mass, including
the fixed UV subtraction, for any solution of the two-control equation. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section
def qFreeNLocal (g γ c:ℝ)(w:QSD)(e:QInterval):ℝ:=qNIntegrand g γ w e+γ*(c-qCSection g γ w)*qShapeDensity e*qASection w e^2
lemma qFreeN_jet (g γ c:ℝ)(w:QSD){u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    HasDerivAt (qMassTailP (qFreeStep g γ c w).2) (-(qFreeNLocal g γ c w ⟨u,Ioo_subset_Icc_self U⟩)) u:=by
  let e:QInterval:=⟨u,Ioo_subset_Icc_self U⟩
  change HasDerivAt (qMassTailP (qNStep g γ w+(c-qCSection g γ w) • (γ • qTSOp (qASection w^2)))) _ u
  rw[qMassTail_add,qMassTail_smul,qMassTail_smul]
  have D:=((qMassTail_jet qSW_good (qASection w^2) U).const_mul γ).const_mul (c-qCSection g γ w)
  apply ((qNIntegrand_jet g γ w U).add D).congr_deriv
  rw[qEvalP_at _ e.2];change -qNIntegrand g γ w e+(c-qCSection g γ w)*(γ*(-(qShapeDensity u*(qASection w e)^2)))=_
  unfold qFreeNLocal;ring
lemma qFreeN_exact (g γ a c:ℝ)(y:QSY)(u:QInterval):
    let w:QSD:=(a^2,y);let h:=qHairH a y.1;let p:=qHairP a y.1
    a^4*qFreeNLocal g γ c w u=γ*qRemLocal g γ (a^2*c) h p u-
      2*γ*qNormSlope u*qDerivativeRatio h p u^2*(a^4*((1-(u:ℝ))*y.2 u)):=by
  dsimp only;rw[qRemLocal,qHairA_evaluate a y u];unfold qHairP qHairH;rw[qEvaluate_apply,qHExt_evaluate _ y]
  unfold qFreeNLocal qNIntegrand;ring
lemma qFreeNMassFlux (g γ a c:ℝ){y:QSY}(Y:y=qFreeStep g γ c (a^2,y)){u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    let h:=qHairH a y.1;let p:=qHairP a y.1;let t:=a^2*c
    HasDerivAt (fun x=>Real.exp (-(qSolvedLapse γ (qHairField a y.1) x))*(a^4*qMassTailP y.2 x)) ((-γ)*qRemWeight g γ t h p u) u:=by
  dsimp only;have R:=qHairH_reg a y.1;have V:=qFromRatio_seed R
  have K:y.2=(qFreeStep g γ c (a^2,y)).2:=congrArg Prod.snd Y
  have D:=qFreeN_jet g γ c (a^2,y) U;rw[←K] at D
  apply ((qSolvedLapse_jet V γ U).neg.exp.fun_mul (D.const_mul (a^4))).congr_deriv
  let e:QInterval:=⟨u,Ioo_subset_Icc_self U⟩
  have Z:=qFreeN_exact g γ a c y e
  have N:qSeedNorm (qHairField a y.1) u=qNormSlope u*qDerivativeRatio (qHairH a y.1) (qHairP a y.1) u^2:=by rw[qHairField,qSeedNorm,qNormSlope,(qFromRatio_jet R ⟨U.1,U.2.le⟩).deriv];ring
  simp only[Pi.neg_apply];unfold qRemWeight;change _=(-γ)*(Real.exp (-(qSolvedLapse γ (qHairField a y.1) u))*_)
  rw[show qSeedNorm (qFromRatio (qHairH a y.1)) u=_ from N,qMassTailP,qEvalP_at _ e.2];unfold qHairField;dsimp only at Z;linear_combination -(Real.exp (-(qSolvedLapse γ (qFromRatio (qHairH a y.1)) u)))*Z
theorem qFree_subtracted_mass (g γ a c:ℝ){y:QSY}(Y:y=qFreeStep g γ c (a^2,y)){u:ℝ}(U:u∈Ioc (0:ℝ) 1):
    qMassSubtracted g γ (a^2*c) (qHairH a y.1) u=a^4*qMassTailP y.2 u:=by
  let h:=qHairH a y.1;let p:=qHairP a y.1;let v:=qHairField a y.1;let t:=a^2*c
  let L:=qSolvedLapse γ v;let f:=fun x=>Real.exp (-(L x))*(a^4*qMassTailP y.2 x)
  have R:=qHairH_reg a y.1;have V:=qFromRatio_seed R
  have M:Icc u 1⊆Icc (0:ℝ) 1:=Icc_subset_Icc_left U.1.le
  have C:ContinuousOn f (Icc u 1):=(Real.continuous_exp.comp_continuousOn (((qSolvedLapse_cont V γ).mono M).neg)).mul (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).mul (qEvaluate_cont y.2).continuousOn))
  have I:IntervalIntegrable (qRemWeight g γ t h p) volume u 1:=by apply (qRem_integrable R g γ t).mono_set;rw[uIcc_of_le U.2,uIcc_of_le zero_le_one];exact M
  have G:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le U.2 C (fun x X=>qFreeNMassFlux g γ a c Y ⟨U.1.trans X.1,X.2⟩) (I.const_mul (-γ))
  have B:f 1=0:=by simp[f,qMassTailP]
  rw[B,zero_sub,intervalIntegral.integral_const_mul] at G
  rw[qMassSubtracted_at_cutoff R g γ t U];change _=a^4*qMassTailP y.2 u
  change (-γ)*(∫x in u..1,qRemWeight g γ t h p x)= -(Real.exp (-(L u))*(a^4*qMassTailP y.2 u)) at G
  rw[Real.exp_neg] at G;change γ*Real.exp (L u)*(∫x in u..1,qRemWeight g γ t h p x)=_;field_simp[Real.exp_ne_zero _] at G;linear_combination -G
lemma qFree_mass_value (g γ a c:ℝ){y:QSY}(Y:y=qFreeStep g γ c (a^2,y)){u:ℝ}(U:u∈Ioc (0:ℝ) 1):
    let w:QSD:=(a^2,y);let e:QInterval:=⟨u,Ioc_subset_Icc_self U⟩
    qAreaMass g γ (a^2*c) (qHairField a y.1) u=(1-u)*a^2*(a^2*y.2 e-γ*qRed u^2*qLogSlope u*qHSection w e^2):=by
  dsimp only;have G:=qFree_subtracted_mass g γ a c Y U
  rw[qMassSubtracted,qCounter,qMass_independent U.1,qMassTailP,qEvalP_at _ (Ioc_subset_Icc_self U),qHairH] at G
  let e:QInterval:=⟨u,Ioc_subset_Icc_self U⟩
  change qAreaMass g γ _ (qHairField a y.1) u+γ*((1-u)*qRed u^2*qLogSlope u*(a*qHExt (a^2) y.1 e)^2)=_ at G
  rw[qHExt_evaluate (a^2) y e] at G;linear_combination G
#print axioms qFree_mass_value
end
end AdS4CFT3.Scalar.Thermal
