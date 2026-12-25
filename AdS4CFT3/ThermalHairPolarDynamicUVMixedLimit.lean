import AdS4CFT3.ThermalHairPolarDynamicUVFaceBounds

/-!
# Full mixed UV end and graviton coefficient limit

The mixed coefficient becomes small even after multiplication by
r. The exact rho=0 factorization requires the two cubic BF rates,
and the smooth transverse rho remainder is O(r^-2), enough after
multiplication by r. The graviton scale has a finite positive
AdS boundary limit independent of the BF hair amplitudes.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Filter Set
open scoped Topology

def mixedQCoeff (q:Data):ℝ:=
    2*q.F*q.d*q.gamma^2*q.lam*
      (-6*q.L^2*q.d-8*q.L*q.P^2*q.F*q.d*q.gamma)/(q.L^2*(T q)^2)+
    8*q.gamma^3*q.d^2*q.lam*q.F^2*q.P^2/(q.L*(T q)^2)

def mixedPCoeff (q:Data):ℝ:=
    2*q.F*q.d*q.gamma^2*q.lam*
      (9*q.L^2*q.F+18*q.L*q.P^2*q.F^2*q.gamma+
        4*q.L*q.F*q.d*(q.lam+2)+4*q.P^2*q.F^2*q.d*q.gamma*(q.lam+2))/
        (q.L^2*(T q)^2)-
    24*q.gamma^3*q.d^2*q.lam*q.F^2*q.P^2/(q.L*(T q)^2)

theorem mixed_factor_split (q:Data):mixedPfactor q=mixedQCoeff q*q.Q+mixedPCoeff q*q.P:=by
  unfold mixedPfactor mixedQCoeff mixedPCoeff
  ring

theorem mixed_coefficients_smooth (g l:ℝ) (l2:l+2≠0):
    regularAt g l (uvOrigin l) mixedQCoeff ∧ regularAt g l (uvOrigin l) mixedPCoeff:=by
  have hL:(fromCoordinates g l (uvOrigin l)).L≠0:=by simpa [fromCoordinates,uvOrigin] using l2
  have hT:T (fromCoordinates g l (uvOrigin l))≠0:=by simpa [T,fromCoordinates,uvOrigin] using l2
  have hd:ContDiffAt ℝ 1 (fun y:Coordinates=>(fromCoordinates g l y).d) (uvOrigin l):=by
    simp only [fromCoordinates];fun_prop
  have hf:ContDiffAt ℝ 1 (fun y:Coordinates=>(fromCoordinates g l y).F) (uvOrigin l):=by
    simp only [fromCoordinates];fun_prop
  have hl:ContDiffAt ℝ 1 (fun y:Coordinates=>(fromCoordinates g l y).L) (uvOrigin l):=by
    simp only [fromCoordinates];fun_prop
  have hp:ContDiffAt ℝ 1 (fun y:Coordinates=>(fromCoordinates g l y).P) (uvOrigin l):=by
    simp only [fromCoordinates];fun_prop
  have hg:ContDiffAt ℝ 1 (fun y:Coordinates=>(fromCoordinates g l y).gamma) (uvOrigin l):=by
    simp only [fromCoordinates];fun_prop
  have hLam:ContDiffAt ℝ 1 (fun y:Coordinates=>(fromCoordinates g l y).lam) (uvOrigin l):=by
    simp only [fromCoordinates];fun_prop
  have hTot:ContDiffAt ℝ 1 (fun y:Coordinates=>T (fromCoordinates g l y)) (uvOrigin l):=by
    simp only [T];fun_prop
  constructor
  · unfold regularAt;simp only [mixedQCoeff]
    fun_prop (disch := first | assumption | positivity)
  · unfold regularAt;simp only [mixedPCoeff]
    fun_prop (disch := first | assumption | positivity)

theorem corrected_mixed_face_limit {g l:ℝ} {x:ℝ → Coordinates}
    (gn:g≠0) (ln:l≠0) (l2:l+2≠0)
    (X:Tendsto x atTop (𝓝 (uvOrigin l)))
    (P3:Tendsto (fun r=>r*(x r 3)^3) atTop (𝓝 0))
    (P2Q:Tendsto (fun r=>r*(x r 3)^2*x r 4) atTop (𝓝 0)):
    Tendsto (fun r=>r*correctedV12 (fromCoordinates g l (rhoProjection (x r))))
      atTop (𝓝 0):=by
  let q:ℝ→Data:=fun r=>fromCoordinates g l (x r)
  have j:=coordinates_eventually_nondegenerate gn ln l2 X
  obtain ⟨a,b⟩:=mixed_coefficients_smooth g l l2
  have a0:ContinuousAt (fun y=>mixedQCoeff (fromCoordinates g l y)) (uvOrigin l):=
    (show ContDiffAt ℝ 1 _ _ from a).continuousAt
  have b0:ContinuousAt (fun y=>mixedPCoeff (fromCoordinates g l y)) (uvOrigin l):=
    (show ContDiffAt ℝ 1 _ _ from b).continuousAt
  have a':Tendsto (fun r=>mixedQCoeff (q r)) atTop
    (𝓝 (mixedQCoeff (fromCoordinates g l (uvOrigin l)))):=a0.tendsto.comp X
  have b':Tendsto (fun r=>mixedPCoeff (q r)) atTop
    (𝓝 (mixedPCoeff (fromCoordinates g l (uvOrigin l)))):=b0.tendsto.comp X
  have L:Tendsto (fun r=>(r*(x r 3)^2*x r 4)*mixedQCoeff (q r)+
      (r*(x r 3)^3)*mixedPCoeff (q r)) atTop (𝓝 0):=by
    simpa only [zero_mul,zero_add] using (P2Q.mul a').add (P3.mul b')
  apply L.congr'
  filter_upwards [j] with r h
  rw [rho_projection_data]
  change _=r*correctedV12 (atRho (q r) 0)
  rw [corrected_mixed_face_factored (q r) h.lapse h.speed h.ell h.coupling h.harmonic h.angular h.total,
    mixed_factor_split]
  change _=r*((x r 3)^2*(mixedQCoeff (q r)*(x r 4)+mixedPCoeff (q r)*(x r 3)))
  ring

theorem corrected_mixed_remainder_limit {g l:ℝ} {x:ℝ → Coordinates}
    (gn:g≠0) (ln:l≠0) (l2:l+2≠0)
    (X:Tendsto x atTop (𝓝 (uvOrigin l)))
    (R:∀ᶠ r in atTop,x r 5=(r⁻¹)^2):
    Tendsto (fun r=>r*(correctedV12 (fromCoordinates g l (x r))-
      correctedV12 (fromCoordinates g l (rhoProjection (x r))))) atTop (𝓝 0):=by
  have smooth:regularAt g l (uvOrigin l) correctedV12:=
    (regular_normalized_potentials g l (uvOrigin l) (uv_origin_nondegenerate g l gn ln l2)).2.1
  have pos:∀ᶠ r in atTop,0<x r 5:=by
    filter_upwards [R,eventually_gt_atTop (0:ℝ)] with r h rp
    rw [h]; positivity
  obtain ⟨K,k,B⟩:=smooth_rho_remainder_bounded (f:=correctedV12) smooth X pos
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _
    (show Tendsto (fun r:ℝ=>K*r⁻¹) atTop (𝓝 0) by
      simpa only [mul_zero] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul K)
  filter_upwards [B,R,eventually_gt_atTop (0:ℝ)] with r e h rp
  rw [norm_mul,Real.norm_of_nonneg rp.le]
  rw [h] at e
  apply (mul_le_mul_of_nonneg_left e rp.le).trans_eq
  field_simp [rp.ne'] <;> ring

theorem corrected_mixed_UV_zero {g l:ℝ} {x:ℝ → Coordinates}
    (gn:g≠0) (ln:l≠0) (l2:l+2≠0)
    (X:Tendsto x atTop (𝓝 (uvOrigin l)))
    (R:∀ᶠ r in atTop,x r 5=(r⁻¹)^2)
    (P3:Tendsto (fun r=>r*(x r 3)^3) atTop (𝓝 0))
    (P2Q:Tendsto (fun r=>r*(x r 3)^2*x r 4) atTop (𝓝 0)):
    Tendsto (fun r=>r*correctedV12 (fromCoordinates g l (x r))) atTop (𝓝 0):=by
  have face:=corrected_mixed_face_limit gn ln l2 X P3 P2Q
  have rem:=corrected_mixed_remainder_limit gn ln l2 X R
  apply (show Tendsto (fun r=>r*(correctedV12 (fromCoordinates g l (x r))-
    correctedV12 (fromCoordinates g l (rhoProjection (x r))))+
      r*correctedV12 (fromCoordinates g l (rhoProjection (x r)))) atTop (𝓝 0) by
        simpa only [zero_add] using rem.add face).congr'
  filter_upwards with r;ring

theorem corrected_grav_UV_limit {g l:ℝ} {x:ℝ → Coordinates}
    (gn:g≠0) (ln:l≠0) (l2:l+2≠0)
    (X:Tendsto x atTop (𝓝 (uvOrigin l))):
    Tendsto (fun r=>deformedV11normalized (fromCoordinates g l (x r))) atTop
      (𝓝 (2*l^2/(l+2))):=by
  have J:ContDiffAt ℝ 1 (fun y=>deformedV11normalized (fromCoordinates g l y))
      (uvOrigin l):=(regular_normalized_potentials g l (uvOrigin l)
        (uv_origin_nondegenerate g l gn ln l2)).1
  have h:=J.continuousAt.tendsto.comp X
  have e:deformedV11normalized (fromCoordinates g l (uvOrigin l))=2*l^2/(l+2):=
    grav_uv_bald_limit g l gn ln l2
  rw [e] at h
  exact h

#print axioms corrected_mixed_UV_zero
#print axioms corrected_grav_UV_limit
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
