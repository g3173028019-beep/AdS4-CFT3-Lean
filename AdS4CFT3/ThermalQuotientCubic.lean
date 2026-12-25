import AdS4CFT3.ThermalQuotientGreen

/-! Exact order-λ cubic response sourced by bulk λφ⁴/4 for the homogeneous
BF scalar. The correction is constructed rather than assuming its UV
Wronskian. At fixed unit logarithmic source its finite response equals
minus the positive quartic overlap. Sign conventions: (□−m²)φ=λφ³. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

def qP (u:ℝ):ℝ:=(1-u)*u^(-(1/2):ℝ)
def qCorrection (d:ℝ→ℝ)(u:ℝ):ℝ:= -qStatic u*qGreen d u
def qWronskian (f v:ℝ→ℝ)(u:ℝ):ℝ:=qP u*(f u*deriv v u-v u*deriv f u)
lemma qStatic_diff {u:ℝ}(U:0<u):DifferentiableAt ℝ qStatic u:=by
  have E:=(bfEuler_jets (a:=1/4) (b:=3/4) (by norm_num) (by norm_num) U).1
  have R:DifferentiableAt ℝ qRed u:=((Complex.reCLM.hasFDerivAt.comp_hasDerivAt u E).div_const 2).differentiableAt
  exact (Real.hasDerivAt_rpow_const (p:=(3/4:ℝ)) (Or.inl U.ne')).differentiableAt.mul R
lemma qStatic_pos {u:ℝ}(U:0<u):0<qStatic u:=mul_pos (Real.rpow_pos_of_pos U _) (qRed_positive U)
lemma qCorrection_jet {d:ℝ→ℝ}(D:ContinuousOn d (Icc 0 1)){u:ℝ}(U:u∈Ioc (0:ℝ) 1):
  HasDerivAt (qCorrection d) (-deriv qStatic u*qGreen d u-qStatic u*qGreenSlope d u) u:=by
  apply ((qStatic_diff U.1).hasDerivAt.neg.fun_mul (qGreen_jet D U)).congr_deriv;simp only[Pi.neg_apply];ring
lemma qP_mass {u:ℝ}(U:0<u):qP u*qStatic u^2=(1-u)*u*qRed u^2:=by
  unfold qP qStatic;rw[mul_pow,←Real.rpow_mul_natCast U.le]
  rw[show (1-u)*u^(-(1/2):ℝ)*(u^((3/4:ℝ)*(2:ℕ))*qRed u^2)=(1-u)*(u^(-(1/2):ℝ)*u^((3/4:ℝ)*(2:ℕ)))*qRed u^2 by ring,←Real.rpow_add U];norm_num
theorem qWronskian_from_load {d:ℝ→ℝ}(D:ContinuousOn d (Icc 0 1)){u:ℝ}(U:u∈Ioc (0:ℝ) 1):
    qWronskian qStatic (qCorrection d) u= -qTail d u/2:=by
  rw[qWronskian,(qCorrection_jet D U).deriv,qCorrection]
  rw[show qP u*(qStatic u*(-deriv qStatic u*qGreen d u-qStatic u*qGreenSlope d u)- -(qStatic u)*qGreen d u*deriv qStatic u)= -(qP u*qStatic u^2)*qGreenSlope d u by ring,qP_mass U.1,qGreenSlope,←qTailAvg_eq d u];field_simp[U.1.ne',(qRed_positive U.1).ne'] <;> ring
theorem qWronskian_source {d:ℝ→ℝ}(D:ContinuousOn d (Icc 0 1)){u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    HasDerivAt (qWronskian qStatic (qCorrection d)) (d u/2) u:=by
  have F:qWronskian qStatic (qCorrection d)=ᶠ[𝓝 u] fun x=> -qTail d x/2:=by filter_upwards[isOpen_Ioo.mem_nhds U] with x X;exact qWronskian_from_load D ⟨X.1,X.2.le⟩
  apply (((qTail_d D u).neg.div_const 2).congr_of_eventuallyEq F).congr_deriv
  unfold qLoad;rw[qClamp_eq ⟨U.1.le,U.2.le⟩];ring
theorem qCorrection_trace {d:ℝ→ℝ}(D:ContinuousOn d (Icc 0 1)):
    Tendsto (fun u:ℝ=>qCorrection d u/u^(3/4:ℝ)) (𝓝[>]0) (𝓝 (-(∫v in Ioo (0:ℝ) 1,d v))):=by
  apply (qGreen_response D).neg.congr';filter_upwards[self_mem_nhdsWithin] with u U;have X:0<u:=U
  change -(qRed u*qGreen d u)= -qStatic u*qGreen d u/u^(3/4:ℝ);unfold qStatic;field_simp[(Real.rpow_pos_of_pos X (3/4:ℝ)).ne']
theorem qCubic_observable:
    0<qQuarticOverlap ∧
    (∀u∈Ioo (0:ℝ) 1,HasDerivAt (qWronskian qStatic (qCorrection qQuarticDensity)) ((1/4:ℝ)*u^(-(5/2):ℝ)*qStatic u^4) u) ∧
    HasDerivAt (qCorrection qQuarticDensity) (-deriv qStatic 1*qGreen qQuarticDensity 1-qStatic 1*qGreenSlope qQuarticDensity 1) 1 ∧
    Tendsto (fun u:ℝ=>qCorrection qQuarticDensity u/u^(3/4:ℝ)) (𝓝[>]0) (𝓝 (-qQuarticOverlap)):=by
  refine ⟨qQuartic_positive,fun u U=>?_,qCorrection_jet qQuartic_cont ⟨zero_lt_one,le_rfl⟩,qCorrection_trace qQuartic_cont⟩
  apply (qWronskian_source qQuartic_cont U).congr_deriv;rw[qQuartic_weight U.1];ring
#print axioms qCubic_observable
end
end AdS4CFT3.Scalar.Thermal
