import AdS4CFT3.ThermalQuotientRenormalizedSeed

/-! Exact BF ground-state mass subtraction. For arbitrary regular source
ratios the resulting density is absolutely integrable without imposing
the scalar equation. The finite scheme is fixed by the reference mode f. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

def qRemLocal (g γ t:ℝ)(h p:ℝ→ℝ)(u:ℝ):ℝ:=
  qGreenSlope qUnit u*((1-u)*p u^2/2)+t*qShapeDensity u*qDerivativeRatio h p u^2+
  g/4*qQuarticDensity u*h u^4+4*γ*(1-u)*qQuarticDensity u*qSlopeExt u^3*qDerivativeRatio h p u^2*h u^2
def qRemWeight (g γ t:ℝ)(h p:ℝ→ℝ)(u:ℝ):ℝ:=Real.exp (-(qSolvedLapse γ (qFromRatio h) u))*qRemLocal g γ t h p u
def qMassSubtracted (g γ t:ℝ)(h:ℝ→ℝ)(u:ℝ):ℝ:=qAreaMass g γ t (qFromRatio h) u+γ*qCounter h u
lemma qQuartic_density_factor {u:ℝ}(U:0<u):qQuarticDensity u=(1/2)*sqrt u*qRed u^4:=by
  rw[qQuarticDensity,mul_pow,←Real.rpow_mul_natCast U.le,Real.sqrt_eq_rpow];norm_num;ring
lemma qNormSlope_factor {u:ℝ}(U:0<u):qNormSlope u=sqrt u*qRed u^2*qLogSlope u^2:=by
  have S:=qReduced_kinetic U
  have J:(3/4*qRed u+u*deriv qRed u)=qRed u*qLogSlope u:=by rw[qSlope_formula U];field_simp[(qRed_positive U).ne'] <;> ring
  rw[J,mul_pow] at S;unfold qNormSlope;linear_combination (sqrt u)*S+(deriv qStatic u)^2*(Real.sq_sqrt U.le).symm
lemma qRem_identity {h p:ℝ→ℝ}(H:QSourceRatio h p)(g γ t:ℝ){u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    qAreaLoad g t (qFromRatio h) u-deriv (qCounter h) u+2*γ*qSeedNorm (qFromRatio h) u*qCounter h u=qRemLocal g γ t h p u:=by
  have D:u∈Ioc (0:ℝ) 1:=⟨U.1,U.2.le⟩
  have G:=ground_state_subtraction U (H.jet u D).differentiableAt
  have K:qKinetic h u=qGreenSlope qUnit u*((1-u)*p u^2/2):=by
    rw[qKinetic,qM,qP_mass U.1,(H.jet u D).deriv,qGreenSlope,qUnit_avg];field_simp[U.1.ne',(qRed_positive U.1).ne'] <;> ring
  have F:qCounter h u=(1-u)*qRed u^2*qLogSlope u*h u^2:=by rw[qCounter,qMass_independent U.1]
  have S:qSeedNorm (qFromRatio h) u=qNormSlope u*qDerivativeRatio h p u^2:=by rw[qSeedNorm,qNormSlope,(qFromRatio_jet H D).deriv];ring
  have E:qAreaLoad g t (qFromRatio h) u=qBare h u+t*qShapeDensity u*qDerivativeRatio h p u^2+g/4*qQuarticDensity u*h u^4:=by
    rw[qAreaLoad,qAreaP,qPotential,qShapeDensity,qBare,qQuartic_weight U.1]
    change _=qP u*(deriv (qFromRatio h) u)^2-(9/16)*u^(-(5/2):ℝ)*(qStatic u*h u)^2+_+_
    rw[(qFromRatio_jet H D).deriv,qFromRatio];ring
  rw[E,G,K,S,F,qNormSlope_factor U.1,qRemLocal,qSlopeExt,if_neg U.1.ne',qQuartic_density_factor U.1];ring
lemma qRem_integrable {h p:ℝ→ℝ}(H:QSourceRatio h p)(g γ t:ℝ):IntervalIntegrable (qRemWeight g γ t h p) volume 0 1:=by
  have R:=qDerivativeRatio_cont H;have C:=H.hcont;have P:=H.pcont
  have K:= (qGreen_integrable (show ContinuousOn qUnit (Icc 0 1) from continuousOn_const)).mul_continuousOn (show ContinuousOn (fun u=>((1-u)*p u^2/2)) (uIcc 0 1) by rw[uIcc_of_le zero_le_one];exact ((continuousOn_const.sub continuousOn_id).mul (P.pow 2)).div_const _)
  have S:IntervalIntegrable (fun u=>t*qShapeDensity u*qDerivativeRatio h p u^2) volume 0 1:=(qShape_integrable.const_mul t).mul_continuousOn (by rw[uIcc_of_le zero_le_one];exact R.pow 2)
  have Q:ContinuousOn (fun u=>g/4*qQuarticDensity u*h u^4) (Icc 0 1):=(continuousOn_const.mul qQuartic_cont).mul (C.pow 4)
  have G:ContinuousOn (fun u=>4*γ*(1-u)*qQuarticDensity u*qSlopeExt u^3*qDerivativeRatio h p u^2*h u^2) (Icc 0 1):=((((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).mul qQuartic_cont).mul (qSlopeExt_cont.pow 3)).mul (R.pow 2)).mul (C.pow 2)
  have A:IntervalIntegrable (qRemLocal g γ t h p) volume 0 1:=((K.add S).add (Q.intervalIntegrable_of_Icc zero_le_one)).add (G.intervalIntegrable_of_Icc zero_le_one)
  exact A.continuousOn_mul (by rw[uIcc_of_le zero_le_one];exact Real.continuous_exp.comp_continuousOn ((qSolvedLapse_cont (qFromRatio_seed H) γ).neg))
lemma qMassSubtracted_flux {h p:ℝ→ℝ}(H:QSourceRatio h p)(g γ t:ℝ){u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    HasDerivAt (fun x=>Real.exp (-(qSolvedLapse γ (qFromRatio h) x))*qMassSubtracted g γ t h x) ((-γ)*qRemWeight g γ t h p u) u:=by
  have D:u∈Ioc (0:ℝ) 1:=⟨U.1,U.2.le⟩;have V:=qFromRatio_seed H
  have F:DifferentiableAt ℝ (qCounter h) u:=(((qPdiv_static U).differentiableAt.mul (qStatic_diff U.1)).mul ((H.jet u D).differentiableAt.pow 2))
  apply ((qSolvedLapse_jet V γ U).neg.exp.fun_mul ((qAreaMass_jet g γ t V U).add (F.hasDerivAt.const_mul γ))).congr_deriv
  simp only[Pi.neg_apply,Pi.add_apply];unfold qRemWeight;rw[←qRem_identity H g γ t U];ring
#print axioms qRem_identity
#print axioms qRem_integrable
end
end AdS4CFT3.Scalar.Thermal
