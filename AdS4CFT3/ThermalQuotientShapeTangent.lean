import AdS4CFT3.ThermalQuotientRadiusKG
import AdS4CFT3.ThermalQuotientConstrainedScalar

/-! Explicit zero-additional-source regular u-coordinate shape correction.
It solves the inhomogeneous radius-shape equation with its independently
computed flux and is admissible in the dynamical Einstein constraints. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

def qUnit (_:ℝ):ℝ:=1
def qShapeMult (u:ℝ):ℝ:=qTailAvg qSquareLoad (sqrt u)/(1+sqrt u)
def qShapeTang (u:ℝ):ℝ:= -qStatic u*qWG qShapeMult qUnit u
lemma qUnit_avg (u:ℝ):qTailAvg qUnit u=1:=by
  by_cases E:u=1
  · subst u;exact qTailAvg_one continuousOn_const
  · apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm E));rw[qTailAvg_eq,qTail];simp[qLoad,qUnit]
lemma qShapeMult_cont:Continuous qShapeMult:=((qTailAvg_cont qSquareLoad_cont).comp Real.continuous_sqrt).div (continuous_const.add Real.continuous_sqrt) (fun x=>show 1+sqrt x≠0 by positivity)
lemma qShapeTang_jet {u:ℝ}(U:u∈Ioc (0:ℝ) 1):HasDerivAt qShapeTang (-deriv qStatic u*qWG qShapeMult qUnit u-qStatic u*qWS qShapeMult qUnit u) u:=by
  apply ((qStatic_diff U.1).hasDerivAt.neg.fun_mul (qWG_jet qShapeMult_cont.continuousOn (show ContinuousOn qUnit (Icc 0 1) from continuousOn_const) U)).congr_deriv;simp;ring
lemma qShapeTang_trace:Tendsto (fun u:ℝ=>qShapeTang u/u^(3/4:ℝ)) (𝓝[>]0) (𝓝 (-(2*qShapeOverlap))):=by
  have J:=qWG_response qShapeMult_cont.continuousOn (show ContinuousOn qUnit (Icc 0 1) from continuousOn_const)
  have E:qShapeMult 0=2*qShapeOverlap:=by rw[qShapeMult,Real.sqrt_zero,qTailAvg_zero,transformed_shape_overlap];ring
  have I:(∫x in Ioo (0:ℝ) 1,qUnit x)=1:=by simp[qUnit,Real.volume_Ioo]
  rw[E,I,mul_one] at J;apply J.neg.congr';filter_upwards[self_mem_nhdsWithin] with u U
  change -(qRed u*qWG qShapeMult qUnit u)=_;rw[qShapeTang,qStatic];field_simp[(Real.rpow_pos_of_pos (show 0<u from U) (3/4:ℝ)).ne']
lemma qShapeTang_flux {u:ℝ}(U:u∈Ioc (0:ℝ) 1):qWronskian qStatic qShapeTang u= -qTail qSquareLoad (sqrt u)/2:=by
  have H:=Real.sqrt_pos.mpr U.1;have P:=qRed_positive U.1
  rw[qWronskian,(qShapeTang_jet U).deriv,qShapeTang]
  rw[show qP u*(qStatic u*(-deriv qStatic u*qWG qShapeMult qUnit u-qStatic u*qWS qShapeMult qUnit u)- -(qStatic u)*qWG qShapeMult qUnit u*deriv qStatic u)= -(qP u*qStatic u^2)*qWS qShapeMult qUnit u by ring,qP_mass U.1,qWS,qLoad,qClamp_eq (Ioc_subset_Icc_self U),qShapeMult,qGreenSlope,qUnit_avg,←qTailAvg_eq qSquareLoad (sqrt u)]
  field_simp[U.1.ne',P.ne',show 1+sqrt u≠0 by positivity];ring_nf;rw[Real.sq_sqrt U.1.le];ring
lemma qShapeTang_Wjet {u:ℝ}(U:u∈Ioo (0:ℝ) 1):HasDerivAt (qWronskian qStatic qShapeTang) (-qStatic u*deriv qBDerivFlux u) u:=by
  have E:qWronskian qStatic qShapeTang=ᶠ[𝓝 u] fun x=> -qTail qSquareLoad (sqrt x)/2:=by filter_upwards[isOpen_Ioo.mem_nhds U] with x X using qShapeTang_flux ⟨X.1,X.2.le⟩
  apply HasDerivAt.congr_of_eventuallyEq _ E
  apply (((qTail_d qSquareLoad_cont (sqrt u)).comp u (Real.hasDerivAt_sqrt U.1.ne')).neg.div_const 2).congr_deriv
  have M:sqrt u∈Icc (0:ℝ) 1:=⟨Real.sqrt_nonneg _,by nlinarith[Real.sq_sqrt U.1.le,U.2]⟩
  rw[qLoad,qClamp_eq M,qSquareLoad,Real.sq_sqrt U.1.le];rw[show -qStatic u*deriv qBDerivFlux u= -(qStatic u*deriv qBDerivFlux u) by ring,qShapeLoad_from_KG U]
  field_simp[(Real.sqrt_pos.mpr U.1).ne'] <;> ring
lemma qShapeTang_d2 {u:ℝ}(U:u∈Ioo (0:ℝ) 1):DifferentiableAt ℝ (deriv qShapeTang) u:=by
  have F:qStatic u≠0:=(qStatic_pos U.1).ne'
  have P:qP u≠0:=(mul_pos (sub_pos.mpr U.2) (Real.rpow_pos_of_pos U.1 (-(1/2):ℝ))).ne'
  have K:deriv qShapeTang=ᶠ[𝓝 u] fun x=>(qWronskian qStatic qShapeTang x/qP x+qShapeTang x*deriv qStatic x)/qStatic x:=by
    filter_upwards[isOpen_Ioo.mem_nhds U] with x X
    have N:qP x≠0:=(mul_pos (sub_pos.mpr X.2) (Real.rpow_pos_of_pos X.1 (-(1/2):ℝ))).ne'
    rw[qWronskian];field_simp[N,(qStatic_pos X.1).ne'] <;> ring
  exact ((((qShapeTang_Wjet U).differentiableAt.div (qP_jet U.1).differentiableAt P).add ((qShapeTang_jet ⟨U.1,U.2.le⟩).differentiableAt.mul (qStatic_diff2 U.1))).div (qStatic_diff U.1) F).congr_of_eventuallyEq K
theorem radius_tangent_KG {u:ℝ}(U:u∈Ioo (0:ℝ) 1):qLinear qShapeTang u= -deriv qBDerivFlux u:=by
  have J:=qWronskian_KG qStatic qShapeTang U.1 (qStatic_diff U.1) (qStatic_diff2 U.1) (qShapeTang_jet ⟨U.1,U.2.le⟩).differentiableAt (qShapeTang_d2 U)
  rw[qStatic_KG U,mul_zero,sub_zero,(qShapeTang_Wjet U).deriv,←qLinear_scale qShapeTang U.1] at J
  apply mul_left_cancel₀ (qStatic_pos U.1).ne';apply mul_left_cancel₀ (Real.rpow_pos_of_pos U.1 (3/2:ℝ)).ne';linear_combination J
#print axioms radius_tangent_KG
#print axioms qShapeTang_trace
end
end AdS4CFT3.Scalar.Thermal
