import AdS4CFT3.ThermalQuotientExactHairKG

/-! The finite-amplitude branch has the stipulated physical 4πT=2,
verified in areal radius on the actual metric; the mass vanishes at the
horizon only relative to the correct Schwarzschild vacuum at its radius. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

lemma qHair_hlapse (γ a:ℝ)(y:QSY):qSolvedLapse γ (qHairField a y.1) 1=a^2*qLSection γ (a^2,y):=by
  let w:QSD:=(a^2,y)
  have E:(∫x in (0:ℝ)..1,qSeedNorm (qHairField a y.1) x)=a^2*(∫x in (0:ℝ)..1,qNormSlope x*qEvaluate (qASection w^2) x):=by
    rw[←intervalIntegral.integral_const_mul];apply intervalIntegral.integral_congr;intro x X;rw[uIcc_of_le zero_le_one] at X
    change qSeedNorm (qHairField a y.1) x=a^2*(qNormSlope x*qEvaluate (qASection w^2) x)
    rcases X.1.eq_or_lt with Z|P
    · subst x;simp[qSeedNorm,qNormSlope]
    · let e:QInterval:=⟨x,X⟩;rw[qHairField,(show qSeedNorm (qFromRatio (qHairH a y.1)) x=x*(deriv (qFromRatio (qHairH a y.1)) x)^2 from rfl),(qFromRatio_jet (qHairH_reg a y.1) ⟨P,X.2⟩).deriv,qEvalP_at _ X]
      change x*(deriv qStatic x*qDerivativeRatio _ _ e)^2=a^2*(x*deriv qStatic x^2*qASection w e^2);rw[qHairA_evaluate a y e];ring
  unfold qSolvedLapse;rw[E];change _=a^2*(2*γ*(∫x in (0:ℝ)..1,qNormSlope x*qEvaluate (qASection w^2) x));ring
lemma qHair_hpotential (g γ a:ℝ)(y:QSY):γ*qPotential g (qHairField a y.1 1)=a^2*qVSection g γ (a^2,y):=by
  change γ*qPotential g (qStatic 1*(a*qHExt (a^2) y.1 qHorizonP))=_
  rw[qHExt_evaluate _ y qHorizonP];unfold qPotential qVSection;change _=a^2*(γ*(-(9/8)*(qStatic 1*qHSection (a^2,y) qHorizonP)^2+g/4*a^2*(qStatic 1*qHSection (a^2,y) qHorizonP)^4));ring
lemma qSection_smooth (g γ:ℝ)(y:QSY):ContDiffAt ℝ 1 (qLSection γ) (0,y) ∧ ContDiffAt ℝ 1 (qVSection g γ) (0,y) ∧ ContDiffAt ℝ 1 (qKSection g γ) (0,y):=by
  have S:ContDiffAt ℝ 1 (fun w:QSD=>w.1) (0,y):=contDiffAt_fst
  have P:ContDiffAt ℝ 1 (fun w:QSD=>qPSolve w.2.1) (0,y):=by unfold qPSolve;fun_prop
  have H:ContDiffAt ℝ 1 qHSection (0,y):=contDiffAt_const.add (S.smul (qIGOp.contDiff.contDiffAt.comp _ P))
  have A:ContDiffAt ℝ 1 qASection (0,y):=H.add (S.smul (contDiffAt_const.mul P))
  have L:ContDiffAt ℝ 1 (qLSection γ) (0,y):=contDiffAt_const.mul (qEvH.contDiff.contDiffAt.comp _ (qINOp.contDiff.contDiffAt.comp _ (A.pow 2)))
  have E:ContDiffAt ℝ 1 (fun w=>qStatic 1*qEvH (qHSection w)) (0,y):=contDiffAt_const.mul (qEvH.contDiff.contDiffAt.comp _ H)
  have V:ContDiffAt ℝ 1 (qVSection g γ) (0,y):=contDiffAt_const.mul ((contDiffAt_const.mul (E.pow 2)).add ((contDiffAt_const.mul S).mul (E.pow 4)))
  have C:ContDiffAt ℝ 1 (qCSection g γ) (0,y):=qShapeC_smooth S L V rfl
  exact ⟨L,V,by unfold qKSection;fun_prop (disch:=first|assumption)⟩
def qHairR (g γ a:ℝ):ℝ:=1/qHInv (a^2) (qLSection γ (qHairParam g γ a)) (qVSection g γ (qHairParam g γ a))
lemma qAreaCoeff_eventual (g γ:ℝ):∀ᶠ a:ℝ in 𝓝 0,0<3-2*a^2*qVSection g γ (qHairParam g γ a):=by
  have V:=(qSection_smooth g γ (qBaseY g γ)).2.1.continuousAt
  have C:ContinuousAt (fun w:QSD=>3-2*w.1*qVSection g γ w) (qBaseD g γ):=continuousAt_const.sub ((continuousAt_const.mul continuousAt_fst).mul V)
  exact (qHairParam_limit g γ).eventually (continuousAt_const.eventually_lt C (by norm_num[qBaseD]))
theorem hair_cone_exact (g γ:ℝ):∀ᶠ a:ℝ in 𝓝 0,0<qHairR g γ a ∧ qShapeShift (qHairR g γ a)=qHairT g γ a ∧
    Tendsto (qConeReading g γ (qHairR g γ a) (qHairSolution g γ a)) (𝓝[<](1:ℝ)) (𝓝 2):=by
  filter_upwards[qAreaCoeff_eventual g γ] with a A
  let w:=qHairParam g γ a;let b:=qHInv (a^2) (qLSection γ w) (qVSection g γ w)
  have E:=qShapeC_exact (a^2) (qLSection γ w) (qVSection g γ w) A;have P:0<b:=E.1
  have R:0<qHairR g γ a:=one_div_pos.mpr P
  have V:=qFromRatio_seed (qHairH_reg a w.2.1)
  have C:=actual_areal_temperature g γ R V
  have T:qAreaTemperature g γ (qHairR g γ a) (qHairSolution g γ a)=2:=by
    unfold qAreaTemperature;rw[mul_assoc 2 γ]
    change Real.exp (-(qSolvedLapse γ (qHairField a w.2.1) 1))*((3-2*(γ*qPotential g (qHairField a w.2.1 1)))*(1/b)-1/(1/b))=2
    rw[qHair_hlapse γ a w.2,qHair_hpotential g γ a w.2,one_div_one_div]
    have M:(3-2*(a^2*qVSection g γ w))*(1/b)-b=2*Real.exp (a^2*qLSection γ w):=by convert E.2.2 using 1 <;> ring
    change Real.exp (-(a^2*qLSection γ w))*((3-2*(a^2*qVSection g γ w))*(1/b)-b)=2
    rw[M,Real.exp_neg];field_simp[Real.exp_ne_zero _]
  refine ⟨R,?_,?_⟩
  · change 1-1/(1/b)^2=a^2*qShapeC (a^2) (qLSection γ w) (qVSection g γ w);rw[show 1/(1/b)^2=b^2 by field_simp[P.ne'] ];exact E.2.1
  · change Tendsto _ _ (𝓝 (qAreaTemperature g γ (qHairR g γ a) (qHairSolution g γ a))) at C;rwa[T] at C
#print axioms hair_cone_exact
end
end AdS4CFT3.Scalar.Thermal
