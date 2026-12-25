import AdS4CFT3.ThermalQuotientCanonicalRobin

/-! Integrating-factor form of the variable-radius mass constraint and
amplitude-continuous normalized mass in the true canonical geometry. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

lemma qTailSlab {d:ℝ→ℝ}(D:ContinuousOn d (Ioc 0 1)){u:ℝ}(U:u∈Ioc (0:ℝ) 1):ContinuousOn (fun y=>∫x in y..1,d x) (Icc u 1):=by
  have I:IntegrableOn d (uIcc u 1):=by rw[uIcc_of_le U.2];exact (D.mono (show Icc u 1⊆Ioc (0:ℝ) 1 from fun _ X=>⟨U.1.trans_le X.1,X.2⟩)).integrableOn_Icc
  simpa only[uIcc_of_le U.2] using intervalIntegral.continuousOn_primitive_interval_left I
lemma qAreaLoad_cont (g t:ℝ){v:ℝ→ℝ}(V:QGravitySeed v):ContinuousOn (qAreaLoad g t v) (Ioc 0 1):=by
  have R:ContinuousOn (fun x:ℝ=>x^(-(5/2):ℝ)) (Ioc 0 1):=fun x X=>(Real.continuousAt_rpow_const _ _ (Or.inl X.1.ne')).continuousWithinAt
  have P:ContinuousOn qP (Ioc 0 1):=fun x X=>(qP_jet X.1).continuousAt.continuousWithinAt
  have C:=V.trace.mono Ioc_subset_Icc_self
  exact ((P.add (continuousOn_const.mul (Real.continuous_sqrt.sub continuous_id).continuousOn)).mul (V.regular.pow 2)).add ((continuousOn_const.mul R).mul ((continuousOn_const.mul (C.pow 2)).add (continuousOn_const.mul (C.pow 4))))
theorem exact_area_mass_integral (g γ t:ℝ){v:ℝ→ℝ}(V:QGravitySeed v){u:ℝ}(U:u∈Ioc (0:ℝ) 1):qAreaMass g γ t v u=γ*Real.exp (qSolvedLapse γ v u)*(∫x in u..1,Real.exp (-(qSolvedLapse γ v x))*qAreaLoad g t v x):=by
  have M:Icc u 1⊆Ioc (0:ℝ) 1:=fun _ X=>⟨U.1.trans_le X.1,X.2⟩
  have L:ContinuousOn (qSolvedLapse γ v) (Icc u 1):=(qSolvedLapse_cont V γ).mono (M.trans Ioc_subset_Icc_self)
  have E:=Real.continuous_exp.comp_continuousOn L.neg
  have J:ContinuousOn (qAreaMass g γ t v) (Icc u 1):=by
    have A:ContinuousOn (qAreaA t) (Icc u 1):=fun x X=>(qAreaA_jet t (M X).1).continuousAt.continuousWithinAt
    exact (A.sub ((Real.continuous_exp.comp_continuousOn L).mul (qTailSlab (qAreaDensity_cont g γ t V) U))).div_const _
  have I:IntervalIntegrable (fun x=>Real.exp (-(qSolvedLapse γ v x))*qAreaLoad g t v x) volume u 1:=(E.mul ((qAreaLoad_cont g t V).mono M)).intervalIntegrable_of_Icc U.2
  have D(x:ℝ)(X:x∈Ioo u 1):HasDerivAt (fun y=>Real.exp (-(qSolvedLapse γ v y))*qAreaMass g γ t v y) ((-γ)*(Real.exp (-(qSolvedLapse γ v x))*qAreaLoad g t v x)) x:=by
    have B:x∈Ioo (0:ℝ) 1:=⟨U.1.trans X.1,X.2⟩
    apply ((qSolvedLapse_jet V γ B).neg.exp.fun_mul (qAreaMass_jet g γ t V B)).congr_deriv;simp only[Pi.neg_apply];ring
  have F:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le U.2 (E.mul J) D (I.const_mul (-γ))
  simp only[Pi.mul_apply,Function.comp_apply,Pi.neg_apply] at F
  rw[intervalIntegral.integral_const_mul,qAreaMass_horizon,mul_zero,Real.exp_neg] at F;field_simp[Real.exp_ne_zero _] at F;linear_combination F

def qCanBare (g γ s t x:ℝ):ℝ:=(qP x+t*qShapeWeight x)*(deriv qStatic x+s*deriv (qCanonicalThird g γ) x)^2+
  (1/2)*x^(-(5/2):ℝ)*(-(9/8)*(qStatic x+s*qCanonicalThird g γ x)^2+g/4*s*(qStatic x+s*qCanonicalThird g γ x)^4)
def qCanDensity (g γ s t x:ℝ):ℝ:=Real.exp (-s*qCanL g γ s x)*qCanBare g γ s t x
def qCanMass (g γ s t u:ℝ):ℝ:=γ*Real.exp (s*qCanL g γ s u)*(∫x in u..1,qCanDensity g γ s t x)
lemma qCanLocal_scaled (g γ a t:ℝ){u:ℝ}(U:u∈Ioc (0:ℝ) 1):qAreaLoad g t (qCanonicalField g γ a) u=a^2*qCanBare g γ (a^2) t u:=by
  rw[qAreaLoad,qCanonicalField,(qMix_jet _ _ (qStatic_diff U.1) (qCanonicalThird_jet g γ U)).deriv]
  unfold qCanBare qAreaP qPotential qMix;ring
lemma qCanMass_scaled (g γ a t:ℝ){u:ℝ}(U:u∈Ioc (0:ℝ) 1):qAreaMass g γ t (qCanonicalField g γ a) u=a^2*qCanMass g γ (a^2) t u:=by
  rw[exact_area_mass_integral g γ t (qCanonicalField_seed g γ a) U,qCanonical_lapse g γ a (Ioc_subset_Icc_self U),qCanMass]
  have E:(∫x in u..1,Real.exp (-(qSolvedLapse γ (qCanonicalField g γ a) x))*qAreaLoad g t (qCanonicalField g γ a) x)=a^2*(∫x in u..1,qCanDensity g γ (a^2) t x):=by
    rw[←intervalIntegral.integral_const_mul];apply intervalIntegral.integral_congr;intro x X;rw[uIcc_of_le U.2] at X
    have B:x∈Ioc (0:ℝ) 1:=⟨U.1.trans_le X.1,X.2⟩
    change Real.exp (-(qSolvedLapse γ (qCanonicalField g γ a) x))*qAreaLoad g t (qCanonicalField g γ a) x=a^2*(Real.exp (-(a^2)*qCanL g γ (a^2) x)*qCanBare g γ (a^2) t x)
    rw[qCanonical_lapse g γ a (Ioc_subset_Icc_self B),qCanLocal_scaled g γ a t B];ring_nf
  rw[E];ring
set_option maxHeartbeats 600000 in
lemma qCanDensity_clamp (g γ:ℝ){u:ℝ}(U:u∈Ioc (0:ℝ) 1):Continuous (fun p:(ℝ×ℝ)×ℝ=>qCanDensity g γ p.1.1 p.1.2 (qSlabClamp u p.2)):=by
  let x:=fun p:(ℝ×ℝ)×ℝ=>qSlabClamp u p.2
  have X:Continuous x:=(qSlabClamp_cont u).comp continuous_snd
  have M(p:(ℝ×ℝ)×ℝ):x p∈Ioc (0:ℝ) 1:=qSlabClamp_mem U _
  have N(p:(ℝ×ℝ)×ℝ):x p∈Icc (0:ℝ) 1:=Ioc_subset_Icc_self (M p)
  have F:=qStatic_cont.comp_continuous X N;have D:=qSeed_static.regular.comp_continuous X M
  have V:=qCanonicalThird_seed g γ;have W:=V.trace.comp_continuous X N;have B:=V.regular.comp_continuous X M
  have PF:=qMix_seed 1 1 qSeed_static V (fun _ Z=>qStatic_diff Z.1) (fun _ Z=>qCanonicalThird_jet g γ Z)
  have A:=(qLapse_cont γ).comp_continuous X N;have C:=(qSolvedLapse_cont PF γ).comp_continuous X N;have E:=(qSolvedLapse_cont V γ).comp_continuous X N
  have P:=(show ContinuousOn qP (Ioc 0 1) from fun s S=>(qP_jet S.1).continuousAt.continuousWithinAt).comp_continuous X M
  have K:=((Real.continuous_sqrt.sub continuous_id):Continuous qShapeWeight).comp X
  have R:Continuous (fun p:(ℝ×ℝ)×ℝ=>(x p)^(-(5/2):ℝ)):=continuous_iff_continuousAt.mpr fun p=>(Real.continuousAt_rpow_const _ _ (Or.inl (M p).1.ne')).comp X.continuousAt
  have SC:Continuous (fun p:(ℝ×ℝ)×ℝ=>p.1.1):=continuous_fst.comp continuous_fst
  have TC:Continuous (fun p:(ℝ×ℝ)×ℝ=>p.1.2):=continuous_snd.comp continuous_fst
  have L:Continuous (fun p:(ℝ×ℝ)×ℝ=>qCanL g γ p.1.1 (x p)):=(((continuous_const.sub SC).mul A).add (SC.mul C)).add (((SC.pow 2).sub SC).mul E)
  have Z:=F.add (SC.mul W);have DX:=D.add (SC.mul B)
  have G:Continuous (fun p:(ℝ×ℝ)×ℝ=>qCanBare g γ p.1.1 p.1.2 (x p)):=
    ((P.add (TC.mul K)).mul (DX.pow 2)).add ((continuous_const.mul R).mul ((continuous_const.mul (Z.pow 2)).add ((continuous_const.mul SC).mul (Z.pow 4))))
  exact (Real.continuous_exp.comp (SC.neg.mul L)).mul G
lemma qCanMass_cont (g γ:ℝ){u:ℝ}(U:u∈Ioc (0:ℝ) 1):Continuous (fun p:ℝ×ℝ=>qCanMass g γ p.1 p.2 u):=by
  let f:(ℝ×ℝ)→ℝ→ℝ:=fun p y=>qCanDensity g γ p.1 p.2 (qSlabClamp u y)
  have H:Continuous f.uncurry:=by change Continuous (fun p:(ℝ×ℝ)×ℝ=>qCanDensity g γ p.1.1 p.1.2 (qSlabClamp u p.2));exact qCanDensity_clamp g γ U
  have I:=continuous_parametric_integral_of_continuous (f:=f) (μ:=volume) (s:=Icc u 1) H isCompact_Icc
  have J:Continuous (fun p:ℝ×ℝ=>∫y in u..1,qCanDensity g γ p.1 p.2 y):=by
    apply I.congr;intro p;rw[intervalIntegral.integral_of_le U.2,←integral_Icc_eq_integral_Ioc];apply setIntegral_congr_fun measurableSet_Icc;intro y Y;change qCanDensity g γ p.1 p.2 (qSlabClamp u y)=_;rw[qSlabClamp_eq Y]
  have L:Continuous (fun p:ℝ×ℝ=>γ*Real.exp (p.1*qCanL g γ p.1 u)):=by unfold qCanL;fun_prop
  exact L.mul J
lemma qCanMass_zero (g γ:ℝ){u:ℝ}(U:u∈Ioc (0:ℝ) 1):qCanMass g γ 0 0 u=qMass2 γ u:=by
  rw[qMass_green_value γ U,qCanMass];simp only[zero_mul,mul_zero,exp_zero,mul_one,one_mul]
  congr 1;apply intervalIntegral.integral_congr;intro x _;unfold qCanDensity qCanBare qMassLoad;norm_num;ring
#print axioms exact_area_mass_integral
#print axioms qCanMass_scaled
#print axioms qCanMass_cont
end
end AdS4CFT3.Scalar.Thermal
