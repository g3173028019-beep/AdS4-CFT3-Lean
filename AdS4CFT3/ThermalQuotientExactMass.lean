import AdS4CFT3.ThermalQuotientExactRedshift

/-! The quadratic metric is the actual small-source limit of the
finite-amplitude solution of both Einstein constraints for the matched seed,
not only a solution of equations in which higher orders were dropped. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

def qNormBare (g γ s u:ℝ):ℝ:=
  qP u*(deriv qStatic u+s*deriv (qThird g γ) u)^2-(9/16)*u^(-(5/2):ℝ)*(qStatic u+s*qThird g γ u)^2+
    g/8*u^(-(5/2):ℝ)*s*(qStatic u+s*qThird g γ u)^4
def qNormMassDensity (g γ s u:ℝ):ℝ:=Real.exp (-s*qNormalizedLapse g γ s u)*qNormBare g γ s u
def qNormalizedMass (g γ s u:ℝ):ℝ:=γ*Real.exp (s*qNormalizedLapse g γ s u)*∫x in u..1,qNormMassDensity g γ s x
lemma qSeedWeight_scaled (g γ a:ℝ){u:ℝ}(U:u∈Ioc (0:ℝ) 1):
    qSeedWeight g γ (qTaylorScalar g γ a) u=a^2*qNormMassDensity g γ (a^2) u:=by
  rw[qSeedWeight,exact_lapse_polynomial g γ a ⟨U.1.le,U.2⟩,qNormMassDensity,qSeedLoad,(qTaylor_d g γ a U).deriv]
  unfold qTaylorScalar qNormBare;rw[neg_mul];ring
theorem exact_mass_scaled (g γ a:ℝ){u:ℝ}(U:u∈Ioc (0:ℝ) 1):
    qSolvedMass g γ (qTaylorScalar g γ a) u=a^2*qNormalizedMass g γ (a^2) u:=by
  have I:qSeedTail g γ (qTaylorScalar g γ a) u=a^2*(∫x in u..1,qNormMassDensity g γ (a^2) x):=by
    rw[qSeedTail,←intervalIntegral.integral_const_mul];apply intervalIntegral.integral_congr;intro x X;rw[uIcc_of_le U.2] at X;exact qSeedWeight_scaled g γ a ⟨U.1.trans_le X.1,X.2⟩
  rw[qSolvedMass,I,exact_lapse_polynomial g γ a ⟨U.1.le,U.2⟩,qNormalizedMass];ring
lemma qNormalizedMass_cont (g γ:ℝ){u:ℝ}(U:u∈Ioc (0:ℝ) 1):Continuous (fun s=>qNormalizedMass g γ s u):=by
  let x:=fun p:ℝ×ℝ=>max u (min p.2 1);have X:Continuous x:=by unfold x;fun_prop
  have M(p:ℝ×ℝ):x p∈Ioc (0:ℝ) 1:=⟨lt_of_lt_of_le U.1 (le_max_left _ _),max_le U.2 (min_le_right _ _)⟩
  have N(p:ℝ×ℝ):x p∈Icc (0:ℝ) 1:=⟨(M p).1.le,(M p).2⟩
  have F:=qStatic_cont.comp_continuous X N;have D:=qSeed_static.regular.comp_continuous X M
  have V:QGravitySeed (qThird g γ):=qCorrection_seed (qEffective_cont g γ);have W:=V.trace.comp_continuous X N;have B:=V.regular.comp_continuous X M
  have P:= (show ContinuousOn qP (Ioc 0 1) from fun t T=>(qP_jet T.1).continuousAt.continuousWithinAt).comp_continuous X M
  have R:Continuous (fun p:ℝ×ℝ=>(x p)^(-(5/2):ℝ)):=continuous_iff_continuousAt.mpr fun p=>(Real.continuousAt_rpow_const _ _ (Or.inl (M p).1.ne')).comp X.continuousAt
  have A:= (qLapse_cont γ).comp_continuous X N;have C:=(qLapse4_cont g γ).comp_continuous X N;have E:=(qLapse6_cont g γ).comp_continuous X N
  have H:Continuous (fun p:ℝ×ℝ=>qNormMassDensity g γ p.1 (x p)):=by
    change Continuous (fun p=>
      Real.exp (-p.1*(qLapse2 γ (x p)+p.1*(qLapse4 g γ (x p)+p.1*qLapse6 g γ (x p))))*
      (qP (x p)*(deriv qStatic (x p)+p.1*deriv (qThird g γ) (x p))^2-(9/16)*(x p)^(-(5/2):ℝ)*(qStatic (x p)+p.1*qThird g γ (x p))^2+
       g/8*(x p)^(-(5/2):ℝ)*p.1*(qStatic (x p)+p.1*qThird g γ (x p))^4))
    fun_prop (disch:=first | assumption)
  have I:Continuous (fun s:ℝ=>∫y in Icc u 1,qNormMassDensity g γ s (x (s,y))):=continuous_parametric_integral_of_continuous (f:=fun s y=>qNormMassDensity g γ s (x (s,y))) H isCompact_Icc
  have J:Continuous (fun s:ℝ=>∫y in u..1,qNormMassDensity g γ s y):=by
    apply I.congr;intro s;rw[intervalIntegral.integral_of_le U.2,←integral_Icc_eq_integral_Ioc];apply setIntegral_congr_fun measurableSet_Icc;intro y Y
    have Z:x (s,y)=y:=by unfold x;rw[min_eq_left Y.2,max_eq_right Y.1]
    change qNormMassDensity g γ s (x (s,y))=_;rw[Z]
  have L:Continuous (fun s:ℝ=>γ*Real.exp (s*qNormalizedLapse g γ s u)):=by unfold qNormalizedLapse;fun_prop
  exact L.mul J
lemma qMass_green_value (γ:ℝ){u:ℝ}(U:u∈Ioc (0:ℝ) 1):qMass2 γ u=γ*∫x in u..1,qMassLoad x:=by
  have M:Icc u 1⊆Ioc (0:ℝ) 1:=fun _ X=>⟨U.1.trans_le X.1,X.2⟩
  have F:=qStatic_cont.mono (M.trans Ioc_subset_Icc_self);have D:=qSeed_static.regular.mono M
  have P:ContinuousOn qP (Icc u 1):=fun x X=>(qP_jet (M X).1).continuousAt.continuousWithinAt
  have R:ContinuousOn (fun x:ℝ=>x^(-(5/2):ℝ)) (Icc u 1):=fun x X=>(Real.continuousAt_rpow_const _ _ (Or.inl (M X).1.ne')).continuousWithinAt
  have C:ContinuousOn (qMass2 γ) (Icc u 1):=(continuousOn_const.mul (P.mul D)).mul F
  have L:ContinuousOn qMassLoad (Icc u 1):=(P.mul (D.pow 2)).sub ((continuousOn_const.mul R).mul (F.pow 2))
  have I:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le U.2 C (fun x X=>(qMass_jet γ ⟨U.1.trans X.1,X.2⟩).congr_deriv (show -(γ*qMassLoad x)=(-γ)*qMassLoad x by ring)) ((L.intervalIntegrable_of_Icc U.2).const_mul (-γ))
  rw[intervalIntegral.integral_const_mul,qMass_horizon] at I;linarith
lemma qNormalizedMass_zero (g γ:ℝ){u:ℝ}(U:u∈Ioc (0:ℝ) 1):qNormalizedMass g γ 0 u=qMass2 γ u:=by
  rw[qMass_green_value γ U];simp[qNormalizedMass,qNormMassDensity,qNormBare,qMassLoad]
theorem true_constrained_mass_leading (g γ:ℝ){u:ℝ}(U:u∈Ioc (0:ℝ) 1):
    Tendsto (fun a:ℝ=>qSolvedMass g γ (qTaylorScalar g γ a) u/a^2) (𝓝[≠]0) (𝓝 (qMass2 γ u)):=by
  have L:=((qNormalizedMass_cont g γ U).comp (continuous_id.pow 2)).continuousAt (x:=(0:ℝ)) |>.continuousWithinAt.tendsto (s:={0}ᶜ)
  apply (by simpa [Function.comp_def,qNormalizedMass_zero g γ U] using L : Tendsto (fun a:ℝ=>qNormalizedMass g γ (a^2) u) (𝓝[≠]0) (𝓝 (qMass2 γ u))).congr'
  filter_upwards[self_mem_nhdsWithin] with a H;rw[exact_mass_scaled g γ a U];field_simp[(show a≠0 from H)]
#print axioms true_constrained_mass_leading
end
end AdS4CFT3.Scalar.Thermal
