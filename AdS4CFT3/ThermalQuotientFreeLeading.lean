import AdS4CFT3.ThermalQuotientFreeRadiusMap
/-! Actual UV response of the freely moving, self-gravitating horizon. Its
linear radius sensitivity is the overlap of the marginal mode with the
kinetic shape variation; it is not a postulated Landau coefficient. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Interval Topology
noncomputable section
def qReadZ:QProfile→L[ℝ]ℝ:=qEvUV.comp ((-2:ℝ) • qZOp)
def qReadHair:QSY→L[ℝ]ℝ:=qReadZ.comp (ContinuousLinearMap.fst _ _ _)
def qShapeFactor:ℝ:=1+4*qShapeOverlap
def qBareFourth (g γ:ℝ):ℝ:=g*qQuarticOverlap+γ*qGravityOverlap
lemma qShapeFactor_positive:0<qShapeFactor:=by
  have H:=(fixed_area_temperature_bounds (γ:=1) zero_lt_one).1
  rw[shape_temperature_reciprocity] at H
  have F:=qStatic_pos zero_lt_one;unfold qShapeFactor;nlinarith[sq_pos_of_pos F]
lemma qDeltaZ_zero_point {u:ℝ}(U:u∈Ioo (0:ℝ) 1):qZW u*qEvaluate (qDeltaZ (0,0)) u= -(qRed u^2*qShapeBracket u):=by
  rw[qEvalP_at _ (Ioo_subset_Icc_self U),qDeltaZ,qHSection_zero,qASection_zero];simp only[zero_smul,mul_one,sub_zero]
  change qZW u*(qPosX u*(9/(16*(1+sqrt u))-(1-u)*qShapeBD u*qSlopeExt u))=_
  rw[qZW,Real.rpow_neg U.1.le,←Real.sqrt_eq_rpow,qSlopeExt,if_neg U.1.ne'];unfold qPosX qShapeBracket;field_simp[(Real.sqrt_pos.mpr U.1).ne',show 1+sqrt u≠0 by positivity] <;> ring
lemma qDelta_read_source:qReadZ (qDeltaZ (0,0))= -2*qShapeOverlap:=by
  let z:=qDeltaZ (0,0)
  have D(u:ℝ)(U:u∈Ioo (0:ℝ) 1):HasDerivAt (fun x=>(1/2:ℝ)*qShapePrim x) (qZW u*qEvaluate z u) u:=by
    apply ((qShapePrim_jet U).const_mul (1/2)).congr_deriv
    change (1/2)*(-2*qStatic u*deriv qBDerivFlux u)=_;rw[show qZW u*qEvaluate z u=_ from qDeltaZ_zero_point U];linear_combination -(qShapeLoad_from_KG U)
  have I:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one (continuousOn_const.mul qShapePrim_cont) D (qZW_good.mulP z).finite
  change qEvUV ((-2:ℝ) • qZOp z)=_;rw[map_smul,smul_eq_mul,qZOp,qEvUV_kernel,I];simp[qShapePrim,qShapeSurface,qShapeB,qShapeOverlap]
lemma qDelta_read_mass (γ:ℝ):qEvUV (qDeltaN γ (0,0))=γ*qShapeOverlap:=by
  rw[qDeltaN,qASection_zero,one_pow,map_smul,smul_eq_mul,qTSOp,qEvUV_kernel];simp[qShapeOverlap,qEvaluate]
lemma qFree_read_source (g γ c:ℝ):qReadHair (qFreeBase g γ c)= -qBareFourth g γ-2*c*qShapeOverlap:=by
  change qReadZ ((qBaseY g γ).1+(c-qCSection g γ (0,0)) • qDeltaZ (0,0))=_
  rw[map_add,map_smul,smul_eq_mul,show qReadZ (qBaseY g γ).1=_ from qLeading_source g γ,qDelta_read_source,qCSection_zero,qCanThirdCoeff,qBareFourth];ring
lemma qFree_read_mass (g γ c:ℝ):qEvUV (qFreeBase g γ c).2=γ*(c*qShapeOverlap+qBareFourth g γ/4):=by
  change qEvUV ((qBaseY g γ).2+(c-qCSection g γ (0,0)) • qDeltaN γ (0,0))=_
  rw[map_add,map_smul,smul_eq_mul,qLeading_mass,qDelta_read_mass,qCSection_zero,qBareFourth];ring
lemma qFreeState_slice (g γ b:ℝ):∀ᶠ c:ℝ in 𝓝 b,qFreeState g γ b (0,c)=qFreeBase g γ c:=by
  have T:Tendsto (fun c:ℝ=>((0:ℝ),c)) (𝓝 b) (𝓝 (0,b)):=tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards[T.eventually (two_parameter_hair_integral g γ b)] with c C
  exact C.trans (qFree_slice g γ c _)
def qFreeP (g γ b:ℝ)(x:QControl):ℝ:=qReadHair (qFreeState g γ b x)
lemma qFreeP_slice (g γ b:ℝ):∀ᶠ c:ℝ in 𝓝 b,qFreeP g γ b (0,c)= -qBareFourth g γ-2*c*qShapeOverlap:=by
  filter_upwards[qFreeState_slice g γ b] with c C;rw[qFreeP,C,qFree_read_source]
lemma qFreeP_strict (g γ b:ℝ):∃d:QControl→L[ℝ]ℝ,HasStrictFDerivAt (qFreeP g γ b) d (0,b):=by
  obtain ⟨d,D⟩:=qFreeState_jet g γ b;exact ⟨_,qReadHair.hasStrictFDerivAt.comp (0,b) D⟩
#print axioms qFree_read_source
end
end AdS4CFT3.Scalar.Thermal
