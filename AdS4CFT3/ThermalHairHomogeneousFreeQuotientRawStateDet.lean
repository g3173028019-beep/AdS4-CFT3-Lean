import AdS4CFT3.ThermalHairHomogeneousRawAmplitudeRadiusStateChart
import AdS4CFT3.ThermalHairHomogeneousActualRawChartHessianDet

/-! Exact negative orientation of the genuine extensive state
Jacobian in raw amplitude-radius and free-radius coordinates. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter
open scoped Topology

theorem raw_amplitude_radius_state_derivative {vol G a R:ℝ} (rp:0<R):
    HasFDerivAt (rawAmplitudeRadiusStateChart vol G)
      (realThermalJacobian 0 (vol*R/(2*G)) (R*Real.sqrt R) ((3/2)*a*Real.sqrt R)) (a,R):=by
  have D:DifferentiableAt ℝ (rawAmplitudeRadiusStateChart vol G) (a,R):=by
    have S:HasFDerivAt (fun x:ℝ×ℝ=>x.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (a,R):=(ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have sq:DifferentiableAt ℝ (fun x:ℝ×ℝ=>Real.sqrt x.2) (a,R):=(S.sqrt rp.ne').differentiableAt
    unfold rawAmplitudeRadiusStateChart
    fun_prop
  have aJet:HasDerivAt (fun s:ℝ=>(s,R)) ((1:ℝ),0) a:=(hasDerivAt_id' a).prodMk (hasDerivAt_const a R)
  have rJet:HasDerivAt (fun s:ℝ=>(a,s)) ((0:ℝ),1) R:=(hasDerivAt_const R a).prodMk (hasDerivAt_id' R)
  have s1:HasDerivAt (fun s:ℝ=>vol*R^2/(4*G)) 0 a:=hasDerivAt_const _ _
  have a1:HasDerivAt (fun s:ℝ=>R*Real.sqrt R*s) (R*Real.sqrt R) a:=by simpa using (hasDerivAt_id' a).const_mul (R*Real.sqrt R)
  have s2:HasDerivAt (fun s:ℝ=>vol*s^2/(4*G)) (vol*R/(2*G)) R:=by
    apply (((hasDerivAt_id' R).fun_pow 2).const_mul vol |>.div_const (4*G)).congr_deriv
    ring
  have a2:HasDerivAt (fun s:ℝ=>s*Real.sqrt s*a) ((3/2)*a*Real.sqrt R) R:=by
    have H:=((hasDerivAt_id' R).mul ((hasDerivAt_id' R).sqrt rp.ne')).mul_const a
    apply H.congr_deriv
    have h:(Real.sqrt R)^2=R:=Real.sq_sqrt rp.le
    have E:R*(1/(2*Real.sqrt R))=Real.sqrt R/2:=by
      field_simp [(Real.sqrt_pos.mpr rp).ne']
      nlinarith [h]
    rw [E]
    ring
  let L:=realThermalJacobian 0 (vol*R/(2*G)) (R*Real.sqrt R) ((3/2)*a*Real.sqrt R)
  have A:HasDerivAt (fun s:ℝ=>rawAmplitudeRadiusStateChart vol G (s,R)) (L (1,0)) a:=by
    have H:HasDerivAt (fun s:ℝ=>rawAmplitudeRadiusStateChart vol G (s,R)) (0,R*Real.sqrt R) a:=s1.prodMk a1
    simpa [L,realThermalJacobian,smul_eq_mul] using H
  have B:HasDerivAt (fun s:ℝ=>rawAmplitudeRadiusStateChart vol G (a,s)) (L (0,1)) R:=by
    have H:HasDerivAt (fun s:ℝ=>rawAmplitudeRadiusStateChart vol G (a,s)) (vol*R/(2*G),(3/2)*a*Real.sqrt R) R:=s2.prodMk a2
    simpa [L,realThermalJacobian,smul_eq_mul] using H
  exact genuine_chart_derivative_from_independent_curves (L:=L) (u:=(1,0)) (v:=(0,1))
    (t₁:=a) (t₂:=R) (h₁:=fun s=>(s,R)) (h₂:=fun s=>(a,s)) D (by norm_num) rfl rfl aJet rJet A B
    (Eventually.of_forall fun _=>rfl) (Eventually.of_forall fun _=>rfl)

theorem free_quotient_extensive_state_raw_derivative_negative
    {vol G a c:ℝ} (vp:0<vol) (gp:0<G) (an:a≠0) (pos:0<1-a^2*c):
    ∃L:(ℝ×ℝ)→L[ℝ](ℝ×ℝ),HasFDerivAt
      ((rawAmplitudeRadiusStateChart vol G) ∘ freeQuotientAmplitudeRadiusChart) L (a,c)∧realPlaneMapDet L<0:=by
  let R:=freeQuotientHorizonRadius a c
  have rp:0<R:=free_quotient_radius_pos pos
  have A:=free_quotient_amplitude_radius_chart_fderiv pos
  have E:=raw_amplitude_radius_state_derivative (vol:=vol) (G:=G) (a:=a) rp
  have E0:HasFDerivAt (rawAmplitudeRadiusStateChart vol G)
      (realThermalJacobian 0 (vol*R/(2*G)) (R*Real.sqrt R) ((3/2)*a*Real.sqrt R))
      (freeQuotientAmplitudeRadiusChart (a,c)):=E
  refine ⟨_,E0.comp (a,c) A,?_⟩
  rw [real_plane_map_det_mul,real_plane_map_det_thermal,real_plane_map_det_thermal]
  simp only [zero_mul,zero_sub,mul_zero,sub_zero,one_mul]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (div_pos (mul_pos vp rp) (mul_pos (by norm_num) gp))
    (mul_pos rp (Real.sqrt_pos.mpr rp)))) (div_pos (mul_pos (pow_pos rp _) (sq_pos_of_ne_zero an)) (by norm_num))

#print axioms free_quotient_extensive_state_raw_derivative_negative
end AdS4CFT3.Scalar.Thermal.Homogeneous
