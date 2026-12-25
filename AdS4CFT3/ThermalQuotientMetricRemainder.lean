import AdS4CFT3.ThermalQuotientExactMass

/-! A continuous, exact fourth-order mass remainder for the fully solved
metric, obtained by an integrating-factor subtraction. No differentiability
of an unspecified family or black-box interchange of limits is assumed. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

def qExpRel:ℝ→ℝ:=dslope Real.exp 0
lemma qExpRel_cont:Continuous qExpRel:=by
  apply continuous_iff_continuousAt.mpr;intro x;by_cases E:x=0
  · subst x;exact continuousAt_dslope_same.mpr Real.differentiableAt_exp
  · exact (continuousAt_dslope_of_ne E).mpr Real.continuous_exp.continuousAt
lemma qExp_increment (x:ℝ):Real.exp x=1+x*qExpRel x:=by
  have H:=sub_smul_dslope Real.exp 0 x;rw[sub_zero,smul_eq_mul,Real.exp_zero] at H;unfold qExpRel;linarith
def qBareDiff (g γ s u:ℝ):ℝ:=
  qP u*(2*deriv qStatic u*deriv (qThird g γ) u+s*(deriv (qThird g γ) u)^2)-
  (9/16)*u^(-(5/2):ℝ)*(2*qStatic u*qThird g γ u+s*(qThird g γ u)^2)+
  g/8*u^(-(5/2):ℝ)*(qStatic u+s*qThird g γ u)^4
def qWeightDiff (g γ s u:ℝ):ℝ:=Real.exp (-s*qNormalizedLapse g γ s u)*qBareDiff g γ s u-
  qNormalizedLapse g γ s u*qExpRel (-s*qNormalizedLapse g γ s u)*qMassLoad u
def qMassDiff (g γ s u:ℝ):ℝ:=qNormalizedLapse g γ s u*qExpRel (s*qNormalizedLapse g γ s u)*qMass2 γ u+
  γ*Real.exp (s*qNormalizedLapse g γ s u)*(∫x in u..1,qWeightDiff g γ s x)
lemma qWeight_factor (g γ s u:ℝ):qNormMassDensity g γ s u=qMassLoad u+s*qWeightDiff g γ s u:=by
  have B:qNormBare g γ s u=qMassLoad u+s*qBareDiff g γ s u:=by unfold qNormBare qMassLoad qBareDiff;ring
  have H:=qExp_increment (-s*qNormalizedLapse g γ s u);rw[qNormMassDensity,B,qWeightDiff];linear_combination qMassLoad u*H

def qSlabClamp (u x:ℝ):ℝ:=max u (min x 1)
lemma qSlabClamp_cont (u:ℝ):Continuous (qSlabClamp u):=by unfold qSlabClamp;fun_prop
lemma qSlabClamp_mem {u:ℝ}(U:u∈Ioc (0:ℝ) 1)(x:ℝ):qSlabClamp u x∈Ioc 0 1:=⟨lt_of_lt_of_le U.1 (le_max_left _ _),max_le U.2 (min_le_right _ _)⟩
lemma qSlabClamp_eq {x u:ℝ}(X:x∈Icc u 1):qSlabClamp u x=x:=by rw[qSlabClamp,min_eq_left X.2,max_eq_right X.1]
lemma qWeight_clamped (g γ:ℝ){u:ℝ}(U:u∈Ioc (0:ℝ) 1):Continuous (fun p:ℝ×ℝ=>qWeightDiff g γ p.1 (qSlabClamp u p.2)):=by
  let x:=fun p:ℝ×ℝ=>qSlabClamp u p.2;have X:Continuous x:=(qSlabClamp_cont u).comp continuous_snd
  have M(p:ℝ×ℝ):x p∈Ioc (0:ℝ) 1:=qSlabClamp_mem U p.2
  have N(p:ℝ×ℝ):x p∈Icc (0:ℝ) 1:=⟨(M p).1.le,(M p).2⟩
  have F:=qStatic_cont.comp_continuous X N;have D:=qSeed_static.regular.comp_continuous X M
  have V:QGravitySeed (qThird g γ):=qCorrection_seed (qEffective_cont g γ);have W:=V.trace.comp_continuous X N;have B:=V.regular.comp_continuous X M
  have P:= (show ContinuousOn qP (Ioc 0 1) from fun t T=>(qP_jet T.1).continuousAt.continuousWithinAt).comp_continuous X M
  have R:Continuous (fun p:ℝ×ℝ=>(x p)^(-(5/2):ℝ)):=continuous_iff_continuousAt.mpr fun p=>(Real.continuousAt_rpow_const _ _ (Or.inl (M p).1.ne')).comp X.continuousAt
  have A:=(qLapse_cont γ).comp_continuous X N;have C:=(qLapse4_cont g γ).comp_continuous X N;have E:=(qLapse6_cont g γ).comp_continuous X N
  have L:Continuous (fun p:ℝ×ℝ=>qNormalizedLapse g γ p.1 (x p)):=by unfold qNormalizedLapse;fun_prop
  have Y:Continuous (fun p:ℝ×ℝ=>qBareDiff g γ p.1 (x p)):=by unfold qBareDiff;fun_prop
  have Z:Continuous (fun p:ℝ×ℝ=>qMassLoad (x p)):=by unfold qMassLoad;fun_prop
  change Continuous (fun p:ℝ×ℝ=>Real.exp (-p.1*qNormalizedLapse g γ p.1 (x p))*qBareDiff g γ p.1 (x p)-
    qNormalizedLapse g γ p.1 (x p)*qExpRel (-p.1*qNormalizedLapse g γ p.1 (x p))*qMassLoad (x p))
  have K:=qExpRel_cont.comp (continuous_fst.neg.mul L);exact ((Real.continuous_exp.comp (continuous_fst.neg.mul L)).mul Y).sub ((L.mul K).mul Z)
lemma qWeightDiff_int (g γ s:ℝ){u:ℝ}(U:u∈Ioc (0:ℝ) 1):IntervalIntegrable (qWeightDiff g γ s) volume u 1:=by
  have H:= (qWeight_clamped g γ U).comp (continuous_const.prodMk continuous_id (f:=fun _:ℝ=>s))
  have V:ContinuousOn (qWeightDiff g γ s) (Icc u 1):=by
    apply H.continuousOn.congr;intro x X;change _=qWeightDiff g γ s (qSlabClamp u x);rw[qSlabClamp_eq X]
  exact V.intervalIntegrable_of_Icc U.2
lemma qMassDiff_cont (g γ:ℝ){u:ℝ}(U:u∈Ioc (0:ℝ) 1):Continuous (fun s=>qMassDiff g γ s u):=by
  have I:Continuous (fun s:ℝ=>∫x in Icc u 1,qWeightDiff g γ s (qSlabClamp u x)):=continuous_parametric_integral_of_continuous (f:=fun s x=>qWeightDiff g γ s (qSlabClamp u x)) (qWeight_clamped g γ U) isCompact_Icc
  have J:Continuous (fun s:ℝ=>∫x in u..1,qWeightDiff g γ s x):=by
    apply I.congr;intro s;rw[intervalIntegral.integral_of_le U.2,←integral_Icc_eq_integral_Ioc];apply setIntegral_congr_fun measurableSet_Icc;intro x X;change qWeightDiff g γ s (qSlabClamp u x)=_;rw[qSlabClamp_eq X]
  have L:Continuous (fun s:ℝ=>qNormalizedLapse g γ s u):=by unfold qNormalizedLapse;fun_prop
  have K:=qExpRel_cont.comp (continuous_id.mul L);unfold qMassDiff;fun_prop
lemma qMassLoad_int {u:ℝ}(U:u∈Ioc (0:ℝ) 1):IntervalIntegrable qMassLoad volume u 1:=by
  have M:Icc u 1⊆Ioc (0:ℝ) 1:=fun _ X=>⟨U.1.trans_le X.1,X.2⟩
  have F:=qStatic_cont.mono (M.trans Ioc_subset_Icc_self);have D:=qSeed_static.regular.mono M
  have P:ContinuousOn qP (Icc u 1):=fun x X=>(qP_jet (M X).1).continuousAt.continuousWithinAt
  have R:ContinuousOn (fun x:ℝ=>x^(-(5/2):ℝ)) (Icc u 1):=fun x X=>(Real.continuousAt_rpow_const _ _ (Or.inl (M X).1.ne')).continuousWithinAt
  exact ((P.mul (D.pow 2)).sub ((continuousOn_const.mul R).mul (F.pow 2))).intervalIntegrable_of_Icc U.2
lemma qMass_factor (g γ s:ℝ){u:ℝ}(U:u∈Ioc (0:ℝ) 1):qNormalizedMass g γ s u=qMass2 γ u+s*qMassDiff g γ s u:=by
  have I:(∫x in u..1,qNormMassDensity g γ s x)=(∫x in u..1,qMassLoad x)+s*(∫x in u..1,qWeightDiff g γ s x):=by
    simp only[qWeight_factor];rw[intervalIntegral.integral_add (qMassLoad_int U) ((qWeightDiff_int g γ s U).const_mul _),intervalIntegral.integral_const_mul]
  have H:=qExp_increment (s*qNormalizedLapse g γ s u)
  rw[qNormalizedMass,I,qMassDiff,qMass_green_value γ U];linear_combination γ*(∫x in u..1,qMassLoad x)*H
theorem exact_mass_fourth_remainder (g γ a:ℝ){u:ℝ}(U:u∈Ioc (0:ℝ) 1):
    qSolvedMass g γ (qTaylorScalar g γ a) u=a^2*qMass2 γ u+a^4*qMassDiff g γ (a^2) u:=by rw[exact_mass_scaled g γ a U,qMass_factor g γ (a^2) U];ring
#print axioms qMassDiff_cont
#print axioms exact_mass_fourth_remainder
end
end AdS4CFT3.Scalar.Thermal
