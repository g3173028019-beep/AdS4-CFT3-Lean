import AdS4CFT3.ThermalQuotientRadiusBranch
import AdS4CFT3.ThermalQuotientShapeOverlap

/-! The physical, fixed-renormalization-scale Robin coefficient of the
regular varying-radius branch. The shift -log R is forced by r=R/z;
discarding it would lose the unit BF surface term in the response. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

def qRadiusLoad (t:ℝ):ℝ→ℝ:=qRadiusDatum (qRadiusState t)
def qRadiusRel (t z:ℝ):ℝ:=1-t*qWG (qRadiusWeight t) (qRadiusLoad t) z
def qRadiusField (t z:ℝ):ℝ:=qStatic (z^2)*qRadiusRel t z
def qRadiusMean (t:ℝ):ℝ:=∫x in Ioo (0:ℝ) 1,qRadiusLoad t x
def qRadiusSlopeTerm (t:ℝ):ℝ:=t*qRadiusMean t
def qRadiusRobin (μ R:ℝ):ℝ:=3*Real.log 2+Real.log μ-Real.log R-qRadiusSlopeTerm (qShapeShift R)
lemma qRadiusRel_state {t:ℝ}(T:qRadiusSmall t){z:ℝ}(Z:z∈Icc (0:ℝ) 1):qRadiusRel t z=qEvaluate (qRadiusState t) z:=by
  have E:=congrArg (fun h:QProfile=>h ⟨z,Z⟩) (qRadius_fixed T)
  change qRadiusRel t z=qEvaluate (qRadiusState t) (⟨z,Z⟩:QInterval);rw[qEvaluate_apply];exact E.symm
lemma qRadiusLoad_cont (t:ℝ):ContinuousOn (qRadiusLoad t) (Icc 0 1):=qRadiusDatum_cont _
lemma qRadiusMean_limit:Tendsto qRadiusMean (𝓝 0) (𝓝 (2*qShapeOverlap)):=by
  rw[←transformed_shape_overlap]
  have I:IntegrableOn qSquareLoad (Ioo (0:ℝ) 1):=qSquareLoad_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have J:IntegrableOn qShapeMajor (Ioo (0:ℝ) 1):=qShapeMajor_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have G(t:ℝ):|qRadiusMean t-(∫z in Ioo (0:ℝ) 1,qSquareLoad z)|≤‖qRadiusState t-1‖*(∫z in Ioo (0:ℝ) 1,qShapeMajor z):=by
    unfold qRadiusMean;rw[←integral_sub ((qRadiusLoad_cont t).integrableOn_Icc.mono_set Ioo_subset_Icc_self) I,←Real.norm_eq_abs,←integral_const_mul]
    apply norm_integral_le_of_norm_le (J.const_mul _);filter_upwards with z
    change |qSquareLoad z*qEvaluate (qRadiusState t) z-qSquareLoad z|≤‖qRadiusState t-1‖*|qSquareLoad z|
    rw[show qSquareLoad z*qEvaluate (qRadiusState t) z-qSquareLoad z=qSquareLoad z*(qEvaluate (qRadiusState t) z-1) by ring,abs_mul,mul_comm ‖qRadiusState t-1‖]
    exact mul_le_mul_of_nonneg_left ((qRadiusState t-1).norm_coe_le_norm ⟨qClamp z,qClamp_mem z⟩) (abs_nonneg _)
  rw[tendsto_iff_dist_tendsto_zero];apply squeeze_zero' (.of_forall fun _=>dist_nonneg) (.of_forall G)
  simpa using qRadius_norm_limit.mul_const (∫z in Ioo (0:ℝ) 1,qShapeMajor z)
lemma qRadiusSlope_jet:HasDerivAt qRadiusSlopeTerm (2*qShapeOverlap) 0:=by
  rw[hasDerivAt_iff_tendsto_slope_zero]
  apply (qRadiusMean_limit.mono_left nhdsWithin_le_nhds).congr';filter_upwards[self_mem_nhdsWithin] with t T
  simp [qRadiusSlopeTerm,smul_eq_mul,(show t≠0 from T),←mul_assoc]
lemma qShapeShift_jet:HasDerivAt qShapeShift 2 1:=by
  apply ((hasDerivAt_const (1:ℝ) 1).sub ((hasDerivAt_const (1:ℝ) 1).fun_div ((hasDerivAt_id (1:ℝ)).pow 2) (by norm_num))).congr_deriv;norm_num
theorem physical_robin_radius_jet (μ:ℝ):HasDerivAt (qRadiusRobin μ) (-(1+4*qShapeOverlap)) 1:=by
  have S:HasDerivAt (fun R=>qRadiusSlopeTerm (qShapeShift R)) ((2*qShapeOverlap)*2) 1:=qRadiusSlope_jet.comp_of_eq 1 qShapeShift_jet (by norm_num[qShapeShift])
  apply (((hasDerivAt_const (1:ℝ) (3*Real.log 2+Real.log μ)).sub (Real.hasDerivAt_log one_ne_zero)).sub S).congr_deriv;norm_num;ring
theorem physical_robin_temperature_reciprocity (μ γ:ℝ):γ*deriv (qRadiusRobin μ) 1= -qTemperatureCoeff γ:=by rw[(physical_robin_radius_jet μ).deriv,shape_temperature_reciprocity];ring
theorem radius_branch_boundary_trace {μ R:ℝ}(M:0<μ)(A:0<R)(T:qRadiusSmall (qShapeShift R)):
    Tendsto (fun z:ℝ=>qRadiusField (qShapeShift R) z/(z^2)^(3/4:ℝ)+Real.log (μ*z/R))
      (𝓝[>]0) (𝓝 (qRadiusRobin μ R)):=by
  let t:=qShapeShift R
  have W:=qWG_response (qRadiusWeight_cont T.1) (qRadiusLoad_cont t)
  have Q:Tendsto (fun z:ℝ=>qRed (z^2)*qWG (qRadiusWeight t) (qRadiusLoad t) z) (𝓝[>]0) (𝓝 (qRadiusMean t)):=by
    have J:=qRed_doubled.mul W
    rw[qRadiusWeight_zero] at J
    apply (show Tendsto (fun z:ℝ=>qRed (z^2)/qRed z*(qRed z*qWG (qRadiusWeight t) (qRadiusLoad t) z)) (𝓝[>]0) (𝓝 (qRadiusMean t)) by convert J using 1;unfold qRadiusMean;ring_nf).congr'
    filter_upwards[self_mem_nhdsWithin] with z Z;field_simp[(qRed_positive (show 0<z from Z)).ne']
  have J:=((qRed_trace.comp qSquare_zero).add_const (Real.log μ-Real.log R)).sub (Q.const_mul t)
  apply (show Tendsto (fun z:ℝ=>qRed (z^2)+Real.log (z^2)/2+(Real.log μ-Real.log R)-t*(qRed (z^2)*qWG (qRadiusWeight t) (qRadiusLoad t) z)) (𝓝[>]0) (𝓝 (qRadiusRobin μ R)) by convert J using 1 <;> first | rfl | (unfold qRadiusRobin qRadiusSlopeTerm t;ring_nf)).congr'
  filter_upwards[self_mem_nhdsWithin] with z Z;have H:0<z:=Z
  rw[Real.log_div (mul_pos M H).ne' A.ne',Real.log_mul M.ne' H.ne',Real.log_pow,qRadiusField,qRadiusRel,qStatic]
  field_simp[(Real.rpow_pos_of_pos (sq_pos_of_pos H) (3/4:ℝ)).ne'];push_cast;ring
#print axioms radius_branch_boundary_trace
#print axioms physical_robin_temperature_reciprocity
end
end AdS4CFT3.Scalar.Thermal
