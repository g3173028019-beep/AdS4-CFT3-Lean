import AdS4CFT3.ThermalQuotientGravitySource

/-! The cubic correction with a dynamical order-two metric solves its
inhomogeneous Klein--Gordon equation, is regular at the horizon and has
the BF boundary response computed by the same Green operator. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

def qLinear (v:ℝ→ℝ)(u:ℝ):ℝ:=qP u*deriv (deriv v) u+deriv qP u*deriv v u+(9/16)*u^(-(5/2):ℝ)*v u
def qMetricLinear (γ:ℝ)(v:ℝ→ℝ)(u:ℝ):ℝ:=(2*qMass2 γ u+2*u*deriv (qMass2 γ) u)*deriv v u+2*u*qMass2 γ u*deriv (deriv v) u+deriv (qLapse2 γ) u*qP u*deriv v u
def qMetricQuadratic (γ:ℝ)(v:ℝ→ℝ)(u:ℝ):ℝ:=deriv (qLapse2 γ) u*(2*u*qMass2 γ u)*deriv v u
def qThird (g γ:ℝ):ℝ→ℝ:=qCorrection (qEffectiveLoad g γ)
lemma qLinear_scale (v:ℝ→ℝ){u:ℝ}(U:0<u):u^(3/2:ℝ)*qLinear v u=qKG v u:=by
  have X:u^(3/2:ℝ)*u^(-(5/2):ℝ)=u⁻¹:=by rw[←Real.rpow_add U,show (3/2:ℝ)+ -(5/2)= -1 by norm_num,Real.rpow_neg U.le,Real.rpow_one]
  obtain ⟨P,D⟩:=qP_scale U
  unfold qLinear qKG;rw[show 9/(16*u)=9/16*u⁻¹ by ring];linear_combination deriv (deriv v) u*P+deriv v u*D+9/16*v u*X
lemma qLinear_static {u:ℝ}(U:u∈Ioo (0:ℝ) 1):qLinear qStatic u=0:=by
  have E:=qLinear_scale qStatic U.1;rw[qStatic_KG U] at E;exact (mul_eq_zero.mp E).resolve_left (Real.rpow_pos_of_pos U.1 _).ne'
lemma qThird_jet (g γ:ℝ){u:ℝ}(U:u∈Ioc (0:ℝ) 1):DifferentiableAt ℝ (qThird g γ) u:=(qCorrection_jet (qEffective_cont g γ) U).differentiableAt
lemma qThird_jet2 (g γ:ℝ){u:ℝ}(U:u∈Ioo (0:ℝ) 1):DifferentiableAt ℝ (deriv (qThird g γ)) u:=qCorrection_diff2 (qEffective_cont g γ) U
lemma qMetricLinear_flux (γ:ℝ){u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    qMetricLinear γ qStatic u=deriv (qMetricFlux γ) u+deriv (qLapse2 γ) u*qP u*deriv qStatic u:=by
  have J:=((((hasDerivAt_id u).const_mul 2).fun_mul (qMass_jet γ U).differentiableAt.hasDerivAt).fun_mul (qStatic_diff2 U.1).hasDerivAt).deriv
  change deriv (qMetricFlux γ) u=_ at J;rw[J];unfold qMetricLinear;simp only[mul_one,id_eq]
theorem sourced_cubic_Einstein_KG (g γ:ℝ){u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    qLinear (qThird g γ) u=qMetricLinear γ qStatic u+g/4*u^(-(5/2):ℝ)*qStatic u^3:=by
  let v:=qThird g γ;let d:=qEffectiveLoad g γ
  have W:=qWronskian_KG qStatic v U.1 (qStatic_diff U.1) (qStatic_diff2 U.1) (qThird_jet g γ ⟨U.1,U.2.le⟩) (qThird_jet2 g γ U)
  have Z:deriv (qWronskian qStatic v) u=d u/2:=(qWronskian_source (qEffective_cont g γ) U).deriv
  rw[qStatic_KG U,mul_zero,sub_zero,Z,←qLinear_scale v U.1] at W
  have Y:qStatic u*qLinear v u=d u/2:=by apply mul_left_cancel₀ (Real.rpow_pos_of_pos U.1 (3/2:ℝ)).ne';linear_combination W
  have R:=gravity_source_from_metric γ U;rw[←qMetricLinear_flux γ U] at R
  unfold d qEffectiveLoad at Y;rw[qQuartic_weight U.1] at Y
  apply mul_left_cancel₀ (qStatic_pos U.1).ne';change qStatic u*qLinear v u=_;linear_combination Y-(1/2:ℝ)*R
theorem coupled_cubic_dictionary (g γ:ℝ):
    DifferentiableAt ℝ (qThird g γ) 1 ∧
    Tendsto (fun u:ℝ=>qThird g γ u/u^(3/4:ℝ)) (𝓝[>]0) (𝓝 (-(g*qQuarticOverlap+γ*qGravityOverlap))) ∧
    (0≤g→0<γ→0<g*qQuarticOverlap+γ*qGravityOverlap):=by
  refine ⟨qThird_jet g γ ⟨zero_lt_one,le_rfl⟩,?_,fun G P=>add_pos_of_nonneg_of_pos (mul_nonneg G qQuartic_positive.le) (mul_pos P qGravityOverlap_pos)⟩
  rw[←qEffective_integral];exact qCorrection_trace (qEffective_cont g γ)
#print axioms sourced_cubic_Einstein_KG
#print axioms coupled_cubic_dictionary
end
end AdS4CFT3.Scalar.Thermal
