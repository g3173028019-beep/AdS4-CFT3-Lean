import AdS4CFT3.ThermalQuotientCanonicalSeed

/-! Canonical scalar field obeys the correctly shape-deformed, sourced
cubic equation, with the same derivatives that enter the genuine
exponential-lapse metric KG operator. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

def qAreaKG (g t:ℝ)(m χ v:ℝ→ℝ)(u:ℝ):ℝ:=Real.exp (χ u)*deriv (fun x=>Real.exp (-(χ x))*(qAreaP t x-2*x*m x)*deriv v x) u+(9/16)*u^(-(5/2):ℝ)*v u-g/4*u^(-(5/2):ℝ)*v u^3
def qShapeLinear (v:ℝ→ℝ)(u:ℝ):ℝ:=deriv qShapeWeight u*deriv v u+qShapeWeight u*deriv (deriv v) u
lemma qShapeWeight_diff {u:ℝ}(U:0<u):DifferentiableAt ℝ qShapeWeight u:=(Real.hasDerivAt_sqrt U.ne').differentiableAt.sub differentiableAt_id
lemma qAreaKG_eval (g t:ℝ){m χ v:ℝ→ℝ}{u:ℝ}(U:0<u)(M:DifferentiableAt ℝ m u)(C:DifferentiableAt ℝ χ u)(V:DifferentiableAt ℝ (deriv v) u):
    qAreaKG g t m χ v u=qLinear v u+t*qShapeLinear v u-(2*m u+2*u*deriv m u)*deriv v u-2*u*m u*deriv (deriv v) u-
      deriv χ u*(qP u+t*qShapeWeight u-2*u*m u)*deriv v u-g/4*u^(-(5/2):ℝ)*v u^3:=by
  have D:=(((qP_jet U).differentiableAt.hasDerivAt.add ((qShapeWeight_diff U).hasDerivAt.const_mul t)).sub (((hasDerivAt_id u).const_mul 2).fun_mul M.hasDerivAt))
  have J:=((C.hasDerivAt.neg.exp.fun_mul D).fun_mul V.hasDerivAt).deriv
  change deriv (fun x=>Real.exp (-(χ x))*(qAreaP t x-2*x*m x)*deriv v x) u=_ at J
  unfold qAreaKG;rw[J];unfold qLinear qShapeLinear;simp only[Pi.sub_apply,Pi.add_apply,Pi.neg_apply,id_eq,mul_one,Real.exp_neg];field_simp[Real.exp_ne_zero _] <;> ring
lemma qMix_d2 (a b:ℝ){f h:ℝ→ℝ}(F:∀u∈Ioo (0:ℝ) 1,DifferentiableAt ℝ f u)(H:∀u∈Ioo (0:ℝ) 1,DifferentiableAt ℝ h u){u:ℝ}(U:u∈Ioo (0:ℝ) 1)(FF:DifferentiableAt ℝ (deriv f) u)(HH:DifferentiableAt ℝ (deriv h) u):
    HasDerivAt (deriv (qMix a b f h)) (a*deriv (deriv f) u+b*deriv (deriv h) u) u:=by
  have E:deriv (qMix a b f h)=ᶠ[𝓝 u] fun x=>a*deriv f x+b*deriv h x:=by filter_upwards[isOpen_Ioo.mem_nhds U] with x X using (qMix_jet _ _ (F x X) (H x X)).deriv
  exact (((FF.hasDerivAt.const_mul a).add (HH.hasDerivAt.const_mul b)).congr_of_eventuallyEq E)
lemma qCanThird_d2 (g γ:ℝ){u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    HasDerivAt (deriv (qCanonicalThird g γ)) (1*deriv (deriv (qThird g γ)) u+(-(qTemperatureCoeff γ)/2)*deriv (deriv qShapeTang) u) u:=
  qMix_d2 _ _ (fun x X=>qThird_jet g γ ⟨X.1,X.2.le⟩) (fun x X=>(qShapeTang_jet ⟨X.1,X.2.le⟩).differentiableAt) U (qThird_jet2 g γ U) (qShapeTang_d2 U)
lemma qCanField_d (g γ a:ℝ){u:ℝ}(U:u∈Ioc (0:ℝ) 1):HasDerivAt (qCanonicalField g γ a) (a*deriv qStatic u+a^3*deriv (qCanonicalThird g γ) u) u:=qMix_jet _ _ (qStatic_diff U.1) (qCanonicalThird_jet g γ U)
lemma qCanField_d2 (g γ a:ℝ){u:ℝ}(U:u∈Ioo (0:ℝ) 1):HasDerivAt (deriv (qCanonicalField g γ a)) (a*deriv (deriv qStatic) u+a^3*deriv (deriv (qCanonicalThird g γ)) u) u:=
  qMix_d2 _ _ (fun x X=>qStatic_diff X.1) (fun x X=>qCanonicalThird_jet g γ ⟨X.1,X.2.le⟩) U (qStatic_diff2 U.1) (qCanThird_d2 g γ U).differentiableAt
theorem canonical_sourced_equation (g γ:ℝ){u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    qLinear (qCanonicalThird g γ) u+(-(qTemperatureCoeff γ)/2)*qShapeLinear qStatic u=qMetricLinear γ qStatic u+g/4*u^(-(5/2):ℝ)*qStatic u^3:=by
  have X:u∈Ioc (0:ℝ) 1:=⟨U.1,U.2.le⟩
  have J:=((qShapeWeight_diff U.1).hasDerivAt.fun_mul (qStatic_diff2 U.1).hasDerivAt).deriv
  change deriv qBDerivFlux u=qShapeLinear qStatic u at J
  have A:=sourced_cubic_Einstein_KG g γ U;have B:=radius_tangent_KG U;rw[J] at B
  unfold qLinear at A B ⊢
  rw[(qCanThird_d2 g γ U).deriv,show deriv (qCanonicalThird g γ) u=_ from (qMix_jet 1 (-(qTemperatureCoeff γ)/2) (qThird_jet g γ X) (qShapeTang_jet X).differentiableAt).deriv]
  unfold qCanonicalThird qMix;linear_combination A+(-(qTemperatureCoeff γ)/2)*B
#print axioms qAreaKG_eval
#print axioms canonical_sourced_equation
end
end AdS4CFT3.Scalar.Thermal
