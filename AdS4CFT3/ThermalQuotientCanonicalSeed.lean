import AdS4CFT3.ThermalQuotientShapeTangent
import AdS4CFT3.ThermalQuotientFixedTemperature

/-! Full admissibility and boundary observables of the cubic seed for a
canonical (fixed conical temperature) perturbation. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

lemma qShapeTang_seed:QGravitySeed qShapeTang:=by
  have A:=qShapeMult_cont.continuousOn (s:=Icc (0:ℝ) 1);have C:ContinuousOn qUnit (Icc 0 1):=continuousOn_const
  have V:ContinuousOn qShapeTang (Icc 0 1):=qStatic_cont.neg.mul (qWG_cont A C)
  have W:ContinuousOn (qWS qShapeMult qUnit) (Ioc 0 1):=fun x X=>((qLoad_cont A).continuousAt.mul (qSlope_cont C X.1)).continuousWithinAt
  have O:ContinuousOn (deriv qShapeTang) (Ioc 0 1):=by
    have S:ContinuousOn (fun u=> -deriv qStatic u*qWG qShapeMult qUnit u-qStatic u*qWS qShapeMult qUnit u) (Ioc 0 1):=
      (qSeed_static.regular.neg.mul ((qWG_cont A C).mono Ioc_subset_Icc_self)).sub ((qStatic_cont.mono Ioc_subset_Icc_self).mul W)
    exact S.congr fun u U=>(qShapeTang_jet U).deriv
  refine ⟨V,O,?_⟩
  have J:IntervalIntegrable (fun u=>qNormSlope u*(qWG qShapeMult qUnit u)^2) volume 0 1:=qNorm_integrable.mul_continuousOn (by rw[uIcc_of_le zero_le_one];exact (qWG_cont A C).pow 2)
  have K:IntervalIntegrable (fun u=>qLoad qShapeMult u^2*qGreenNormSquare qUnit u) volume 0 1:=(((qLoad_cont A).continuousOn.pow 2).mul (qGreenNormSquare_cont C)).intervalIntegrable_of_Icc zero_le_one
  have B:IntervalIntegrable (fun u=>2*(qNormSlope u*(qWG qShapeMult qUnit u)^2+qLoad qShapeMult u^2*qGreenNormSquare qUnit u)) volume 0 1:=(J.add K).const_mul 2
  rw[intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at B ⊢
  apply B.mono' ((continuousOn_id.mul ((O.mono Ioo_subset_Ioc_self).pow 2)).aestronglyMeasurable measurableSet_Ioo)
  filter_upwards[ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with u U
  change |u*(deriv qShapeTang u)^2|≤_
  rw[abs_of_nonneg (mul_nonneg U.1.le (sq_nonneg _)),(qShapeTang_jet ⟨U.1,U.2.le⟩).deriv,qGreenNormSquare_value qUnit U.1,qWS,qNormSlope]
  nlinarith [mul_nonneg U.1.le (sq_nonneg (deriv qStatic u*qWG qShapeMult qUnit u-qStatic u*(qLoad qShapeMult u*qGreenSlope qUnit u)))]

def qMix (a b:ℝ)(f h:ℝ→ℝ)(u:ℝ):ℝ:=a*f u+b*h u
lemma qMix_jet (a b:ℝ){f h:ℝ→ℝ}{u:ℝ}(F:DifferentiableAt ℝ f u)(H:DifferentiableAt ℝ h u):HasDerivAt (qMix a b f h) (a*deriv f u+b*deriv h u) u:=(F.hasDerivAt.const_mul a).add (H.hasDerivAt.const_mul b)
lemma qMix_seed (a b:ℝ){f h:ℝ→ℝ}(F:QGravitySeed f)(H:QGravitySeed h)(D:∀u∈Ioc (0:ℝ) 1,DifferentiableAt ℝ f u)(E:∀u∈Ioc (0:ℝ) 1,DifferentiableAt ℝ h u):QGravitySeed (qMix a b f h):=by
  have V:ContinuousOn (qMix a b f h) (Icc 0 1):=(continuousOn_const.mul F.trace).add (continuousOn_const.mul H.trace)
  have O:ContinuousOn (deriv (qMix a b f h)) (Ioc 0 1):=by
    have K:ContinuousOn (fun u=>a*deriv f u+b*deriv h u) (Ioc 0 1):=(continuousOn_const.mul F.regular).add (continuousOn_const.mul H.regular)
    exact K.congr fun u U=>(qMix_jet a b (D u U) (E u U)).deriv
  refine ⟨V,O,?_⟩
  have B:=((F.finite.const_mul (a^2)).add (H.finite.const_mul (b^2))).const_mul (2:ℝ)
  rw[intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at B ⊢
  apply B.mono' ((continuousOn_id.mul ((O.mono Ioo_subset_Ioc_self).pow 2)).aestronglyMeasurable measurableSet_Ioo)
  filter_upwards[ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with u U
  have X:u∈Ioc (0:ℝ) 1:=⟨U.1,U.2.le⟩
  change |u*(deriv (qMix a b f h) u)^2|≤_
  rw[abs_of_nonneg (mul_nonneg U.1.le (sq_nonneg _)),(qMix_jet a b (D u X) (E u X)).deriv]
  change _≤2*(a^2*(u*(deriv f u)^2)+b^2*(u*(deriv h u)^2));nlinarith [mul_nonneg U.1.le (sq_nonneg (a*deriv f u-b*deriv h u))]
def qCanonicalThird (g γ:ℝ):ℝ→ℝ:=qMix 1 (-(qTemperatureCoeff γ)/2) (qThird g γ) qShapeTang
def qCanonicalField (g γ a:ℝ):ℝ→ℝ:=qMix a (a^3) qStatic (qCanonicalThird g γ)
lemma qCanonicalThird_jet (g γ:ℝ){u:ℝ}(U:u∈Ioc (0:ℝ) 1):DifferentiableAt ℝ (qCanonicalThird g γ) u:=(qMix_jet _ _ (qThird_jet g γ U) (qShapeTang_jet U).differentiableAt).differentiableAt
lemma qCanonicalThird_seed (g γ:ℝ):QGravitySeed (qCanonicalThird g γ):=qMix_seed _ _ (qCorrection_seed (qEffective_cont g γ)) qShapeTang_seed (fun _ X=>qThird_jet g γ X) (fun _ X=>(qShapeTang_jet X).differentiableAt)
lemma qCanonicalField_seed (g γ a:ℝ):QGravitySeed (qCanonicalField g γ a):=qMix_seed _ _ qSeed_static (qCanonicalThird_seed g γ) (fun _ U=>qStatic_diff U.1) (fun _ U=>qCanonicalThird_jet g γ U)
theorem qCanonicalThird_trace (g γ:ℝ):Tendsto (fun u:ℝ=>qCanonicalThird g γ u/u^(3/4:ℝ)) (𝓝[>]0) (𝓝 (-(g*qQuarticOverlap+γ*qGravityOverlap)+qTemperatureCoeff γ*qShapeOverlap)):=by
  have H:=((coupled_cubic_dictionary g γ).2.1).add (qShapeTang_trace.const_mul (-(qTemperatureCoeff γ)/2))
  convert H using 1
  · ext x;unfold qCanonicalThird qMix;ring
  · ring_nf
#print axioms qCanonicalField_seed
#print axioms qCanonicalThird_trace
end
end AdS4CFT3.Scalar.Thermal
