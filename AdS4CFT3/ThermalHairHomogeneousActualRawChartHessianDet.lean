import AdS4CFT3.ThermalHairHomogeneousActualHorizonStateInverse

/-! # Real two-state determinant transport from genuine chart compositions

Use the actual two-direction Fréchet derivative matrices, not
coordinate-dependent formal partials. Their ordinary determinant
is multiplicative. For the canonical physical horizon source
and state charts, the ratio of their determinants gives the
physical state energy Hessian determinant with precisely the
scalar thermodynamic normalization N. Consequently the ratio
can be evaluated in any genuine nondegenerate raw branch
coordinates, without separately deriving an isothermal column.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous

def realPlaneMapDet (L:(ℝ×ℝ)→L[ℝ](ℝ×ℝ)):ℝ:=
  (L (1,0)).1*(L (0,1)).2-(L (0,1)).1*(L (1,0)).2

theorem real_plane_map_eval (L:(ℝ×ℝ)→L[ℝ](ℝ×ℝ)) (v:ℝ×ℝ):
    L v=v.1 • L (1,0)+v.2 • L (0,1):=by
  have sum:v=v.1 • ((1:ℝ),0)+v.2 • ((0:ℝ),1):=by apply Prod.ext <;> simp
  calc
    L v=L (v.1 • ((1:ℝ),0)+v.2 • ((0:ℝ),1)):=congrArg L sum
    _=_:=by rw [map_add,map_smul,map_smul]

theorem real_plane_map_det_mul (A B:(ℝ×ℝ)→L[ℝ](ℝ×ℝ)):
    realPlaneMapDet (A.comp B)=realPlaneMapDet A*realPlaneMapDet B:=by
  unfold realPlaneMapDet
  simp only [ContinuousLinearMap.comp_apply]
  rw [real_plane_map_eval A (B (1,0)),real_plane_map_eval A (B (0,1))]
  simp [smul_eq_mul]
  ring

theorem real_plane_map_det_thermal (a b c d:ℝ):
    realPlaneMapDet (realThermalJacobian a b c d)=a*d-b*c:=by
  simp [realPlaneMapDet,realThermalJacobian,smul_eq_mul]

namespace RealStaticStateResponse
variable (M:RealStaticStateResponse)

theorem horizon_source_det_readout (p u:ℝ):
    realPlaneMapDet (M.horizonSourceJacobian p u)=u*M.det:=by
  unfold horizonSourceJacobian
  rw [real_plane_map_det_thermal,horizon_source_jacobian_det]
  rfl

theorem horizon_state_det_readout (p u:ℝ):
    realPlaneMapDet (M.horizonStateJacobian p u)= -u*M.σ*M.αa:=by
  unfold horizonStateJacobian
  rw [real_plane_map_det_thermal]
  ring

theorem state_hessian_det_from_actual_raw_determinants
    {p u:ℝ} {L A B:(ℝ×ℝ)→L[ℝ](ℝ×ℝ)}
    (F:A=(M.horizonSourceJacobian p u).comp L)
    (S:B=(M.horizonStateJacobian p u).comp L)
    (bn:realPlaneMapDet B≠0):
    M.σ≠0∧M.αa≠0∧M.stateDet=M.N*(realPlaneMapDet A/realPlaneMapDet B):=by
  have A0:realPlaneMapDet A=u*M.det*realPlaneMapDet L:=by
    rw [F,real_plane_map_det_mul,M.horizon_source_det_readout]
  have B0:realPlaneMapDet B= -u*M.σ*M.αa*realPlaneMapDet L:=by
    rw [S,real_plane_map_det_mul,M.horizon_state_det_readout]
  have sn:M.σ≠0:=fun z=>bn (by rw [B0,z];ring)
  have an:M.αa≠0:=fun z=>bn (by rw [B0,z];ring)
  have un:u≠0:=fun z=>bn (by rw [B0,z];ring)
  have ln:realPlaneMapDet L≠0:=fun z=>bn (by rw [B0,z,mul_zero])
  refine ⟨sn,an,?_⟩
  unfold stateDet
  rw [M.state_hessian_det sn an,A0,B0]
  field_simp [sn,an,un,ln] <;> ring

theorem state_hessian_positive_from_actual_raw_determinants
    {p u:ℝ} {L A B:(ℝ×ℝ)→L[ℝ](ℝ×ℝ)}
    (F:A=(M.horizonSourceJacobian p u).comp L)
    (S:B=(M.horizonStateJacobian p u).comp L)
    (apos:realPlaneMapDet A<0) (bpos:realPlaneMapDet B<0)
    (Np:0<M.N) (curv:0<M.hαα)
    (recip:M.σ*M.ta=M.N*(M.αa*M.jJ-M.αJ*M.ja)):
    ∀s a:ℝ,s≠0∨a≠0→0<M.quadratic s a:=by
  obtain ⟨sn,an,e⟩:=M.state_hessian_det_from_actual_raw_determinants F S bpos.ne
  apply (M.positive_quadratic_iff (M.state_hessian_symmetric sn an recip)).mpr
  refine ⟨curv,?_⟩
  change 0<M.stateDet
  rw [e]
  exact mul_pos Np (div_pos_of_neg_of_neg apos bpos)

end RealStaticStateResponse

#print axioms RealStaticStateResponse.state_hessian_positive_from_actual_raw_determinants
end AdS4CFT3.Scalar.Thermal.Homogeneous
