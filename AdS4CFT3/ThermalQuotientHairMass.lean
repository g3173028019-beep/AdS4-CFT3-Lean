import AdS4CFT3.ThermalQuotientHairMassJet
/-! Integrating the regular mass equation, with the actual horizon boundary
condition, identifies the Banach mass with the uniquely constraint-solved
area metric. No constraint or endpoint mass is postulated. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

theorem exact_hair_subtracted_mass (g γ a:ℝ){y:QSY}(Y:y=qCombinedStep g γ (a^2,y)){u:ℝ}(U:u∈Ioc (0:ℝ) 1):
    qMassSubtracted g γ (a^2*qCSection g γ (a^2,y)) (qHairH a y.1) u=a^4*qMassTailP y.2 u:=by
  let h:=qHairH a y.1;let p:=qHairP a y.1;let v:=qHairField a y.1;let t:=a^2*qCSection g γ (a^2,y)
  let L:=qSolvedLapse γ v;let f:=fun x=>Real.exp (-(L x))*(a^4*qMassTailP y.2 x)
  have R:=qHairH_reg a y.1;have V:=qFromRatio_seed R
  have M:Icc u 1⊆Icc (0:ℝ) 1:=Icc_subset_Icc_left U.1.le
  have C:ContinuousOn f (Icc u 1):=(Real.continuous_exp.comp_continuousOn (((qSolvedLapse_cont V γ).mono M).neg)).mul (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).mul (qEvaluate_cont y.2).continuousOn))
  have I:IntervalIntegrable (qRemWeight g γ t h p) volume u 1:=by apply (qRem_integrable R g γ t).mono_set;rw[uIcc_of_le U.2,uIcc_of_le zero_le_one];exact M
  have G:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le U.2 C (fun x X=>qNIsMassFlux g γ a Y ⟨U.1.trans X.1,X.2⟩) (I.const_mul (-γ))
  have B:f 1=0:=by simp[f,qMassTailP]
  rw[B,zero_sub,intervalIntegral.integral_const_mul] at G
  rw[qMassSubtracted_at_cutoff R g γ t U];change _=a^4*qMassTailP y.2 u
  change (-γ)*(∫x in u..1,qRemWeight g γ t h p x)= -(Real.exp (-(L u))*(a^4*qMassTailP y.2 u)) at G
  rw[Real.exp_neg] at G;change γ*Real.exp (L u)*(∫x in u..1,qRemWeight g γ t h p x)=_;field_simp[Real.exp_ne_zero _] at G;linear_combination -G
lemma qHairMass_value (g γ a:ℝ){y:QSY}(Y:y=qCombinedStep g γ (a^2,y)){u:ℝ}(U:u∈Ioc (0:ℝ) 1):
    let w:QSD:=(a^2,y);let e:QInterval:=⟨u,Ioc_subset_Icc_self U⟩
    qAreaMass g γ (a^2*qCSection g γ w) (qHairField a y.1) u=(1-u)*a^2*(a^2*y.2 e-γ*qRed u^2*qLogSlope u*qHSection w e^2):=by
  dsimp only;have G:=exact_hair_subtracted_mass g γ a Y U
  rw[qMassSubtracted,qCounter,qMass_independent U.1,qMassTailP,qEvalP_at _ (Ioc_subset_Icc_self U),qHairH] at G
  let e:QInterval:=⟨u,Ioc_subset_Icc_self U⟩
  change qAreaMass g γ _ (qHairField a y.1) u+γ*((1-u)*qRed u^2*qLogSlope u*(a*qHExt (a^2) y.1 e)^2)=_ at G
  rw[qHExt_evaluate (a^2) y e] at G;linear_combination G
#print axioms qHairMass_value
end
end AdS4CFT3.Scalar.Thermal
