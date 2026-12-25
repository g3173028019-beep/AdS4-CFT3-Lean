import AdS4CFT3.ThermalHairPolarDynamicTipSmoothScale
import AdS4CFT3.ThermalHairPolarDynamicUVMixedLimit
import AdS4CFT3.ThermalHairPolarDynamicGlobalWeightBound
import AdS4CFT3.ThermalHairPolarDynamicUVNormalizedBlocks

/-!
# Finite-hair compact hyperbolic exterior: uniform lower spectral bound

The exact corrected potential has controlled limits at both
physical ends. Here the necessary background regularity is
stated explicitly in the seven compactified coordinates:
nondegenerate exterior, regular nonextremal horizon KG trace,
strong BF power and transverse metric/mass rate at infinity.
The conclusion computes existence of a *finite* growth upper
bound, not an all-mode stability result.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology

structure FiniteHairExterior (R g l:ℝ) (x:ℝ → Coordinates) : Prop where
  radius : 0<R
  continuous : ContinuousOn x (Ioi R)
  chart : ∀r>R,Nondegenerate (fromCoordinates g l (x r))
  speed : ∀r>R,0<(x r 1)
  rho : ∀r>R,x r 5=(r⁻¹)^2
  tip : ∃ x0:Coordinates,Tendsto x (𝓝[>]R) (𝓝 x0) ∧
    Tip.NondegenerateTip (fromCoordinates g l x0) ∧
    (fromCoordinates g l x0).F=0 ∧
    (fromCoordinates g l x0).d*(fromCoordinates g l x0).Q=
      (fromCoordinates g l x0).P*E (fromCoordinates g l x0)*(fromCoordinates g l x0).rho
  uv : Tendsto x atTop (𝓝 (uvOrigin l))
  cubicP : Tendsto (fun r=>r*(x r 3)^3) atTop (𝓝 0)
  cubicPQ : Tendsto (fun r=>r*(x r 3)^2*x r 4) atTop (𝓝 0)
  transverse : ∃ C:ℝ,1≤C ∧
    (∀ᶠ r in atTop,|x r 1-x r 0|≤C*x r 5) ∧
    (∀ᶠ r in atTop,|x r 6+9/4|≤C*x r 5)

theorem normalized_potential_both_ends {R g l:ℝ} {x:ℝ → Coordinates}
    (gp:0<g) (lp:0<l) (H:FiniteHairExterior R g l x):
    TwoEndedPotential R
      (fun r=>normalizedGrav (fromCoordinates g l (x r)))
      (fun r=>normalizedMixed (fromCoordinates g l (x r)) r)
      (fun r=>normalizedScalar (fromCoordinates g l (x r)) r):=by
  let q:ℝ→Data:=fun r=>fromCoordinates g l (x r)
  have l2:0<l+2:=by linarith
  have fCont:ContinuousOn (fun r=>(q r).F) (Ioi R):=
    (continuous_apply (1:Fin 7)).comp_continuousOn H.continuous
  have P1:ContinuousOn (fun r=>deformedV11normalized (q r)) (Ioi R):=by
    intro r hr
    have s:ContDiffAt ℝ 1 (fun y=>deformedV11normalized (fromCoordinates g l y)) (x r):=
      (regular_normalized_potentials g l (x r) (H.chart r hr)).1
    exact s.continuousAt.comp_continuousWithinAt (H.continuous r hr)
  have P2:ContinuousOn (fun r=>correctedV12 (q r)) (Ioi R):=by
    intro r hr
    have s:ContDiffAt ℝ 1 (fun y=>correctedV12 (fromCoordinates g l y)) (x r):=
      (regular_normalized_potentials g l (x r) (H.chart r hr)).2.1
    exact s.continuousAt.comp_continuousWithinAt (H.continuous r hr)
  have P3:ContinuousOn (fun r=>correctedV22scaled (q r)) (Ioi R):=by
    intro r hr
    have s:ContDiffAt ℝ 1 (fun y=>correctedV22scaled (fromCoordinates g l y)) (x r):=
      (regular_normalized_potentials g l (x r) (H.chart r hr)).2.2
    exact s.continuousAt.comp_continuousWithinAt (H.continuous r hr)
  have ACont:ContinuousOn (fun r=>normalizedGrav (q r)) (Ioi R):=fCont.mul P1
  have BCont:ContinuousOn (fun r=>normalizedMixed (q r) r) (Ioi R):=
    (continuousOn_id.mul fCont).mul P2
  have CCont:ContinuousOn (fun r=>normalizedScalar (q r) r) (Ioi R):=
    (fCont.mul (continuousOn_id.pow 2)).mul P3
  obtain ⟨x0,T0,J0,f0,kg0⟩:=H.tip
  have near:∀ᶠ r in 𝓝[>]R,R<r:=self_mem_nhdsWithin
  have charts:∀ᶠ r in 𝓝[>]R,Nondegenerate (q r):=
    near.mono (fun r hr=>H.chart r hr)
  obtain ⟨a0,b0,c0⟩:=Tip.actual_weighted_tip_limits T0 J0 f0 kg0 charts
  have rt:Tendsto (fun r:ℝ=>r) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  have bTip:Tendsto (fun r=>normalizedMixed (q r) r) (𝓝[>]R) (𝓝 0):=by
    apply (show Tendsto (fun r=>r*((q r).F*correctedV12 (q r))) (𝓝[>]R) (𝓝 0) by
      simpa using rt.mul b0).congr'
    filter_upwards with r;unfold normalizedMixed;ring
  have cTip:Tendsto (fun r=>normalizedScalar (q r) r) (𝓝[>]R) (𝓝 0):=by
    apply (show Tendsto (fun r=>r^2*((q r).F*correctedV22scaled (q r))) (𝓝[>]R) (𝓝 0) by
      simpa using (rt.pow 2).mul c0).congr'
    filter_upwards with r;unfold normalizedScalar;ring
  have fUV:Tendsto (fun r=>(q r).F) atTop (𝓝 1):=by
    simpa [q,fromCoordinates,uvOrigin] using (tendsto_pi_nhds.mp H.uv) 1
  have aUV:Tendsto (fun r=>normalizedGrav (q r)) atTop (𝓝 (2*l^2/(l+2))):=by
    simpa only [normalizedGrav,one_mul] using fUV.mul (corrected_grav_UV_limit gp.ne' lp.ne' l2.ne' H.uv)
  have rhoUV:∀ᶠ r in atTop,x r 5=(r⁻¹)^2:=
    (eventually_gt_atTop R).mono fun r hr=>H.rho r hr
  have mixed:=corrected_mixed_UV_zero gp.ne' lp.ne' l2.ne' H.uv rhoUV H.cubicP H.cubicPQ
  have bUV:Tendsto (fun r=>normalizedMixed (q r) r) atTop (𝓝 0):=by
    apply (show Tendsto (fun r=>(q r).F*(r*correctedV12 (q r))) atTop (𝓝 0) by
      simpa using fUV.mul mixed).congr'
    filter_upwards with r;unfold normalizedMixed;ring
  obtain ⟨C,C1,F,M⟩:=H.transverse
  have pos:∀ᶠ r in atTop,0<x r 5:=by
    filter_upwards [rhoUV,eventually_gt_atTop (0:ℝ)] with r h rp
    rw [h];positivity
  obtain ⟨K,k,B⟩:=corrected_scalar_UV_bounded gp.ne' lp.ne' l2.ne' H.uv C1 pos F M
  have cUV:∃ K:ℝ,0≤K ∧ ∀ᶠ r in atTop,‖normalizedScalar (q r) r‖≤K:=by
    refine ⟨2*K,by positivity,?_⟩
    filter_upwards [B,rhoUV,fUV.norm.eventually (Iio_mem_nhds (by norm_num:‖(1:ℝ)‖<2)),
      eventually_gt_atTop (0:ℝ)] with r b h f rp
    have e:normalizedScalar (q r) r=(q r).F*(correctedV22scaled (q r)/x r 5):=by
      unfold normalizedScalar
      rw [h];field_simp [rp.ne'] <;> ring
    rw [e,norm_mul]
    exact mul_le_mul f.le b (norm_nonneg _) (by norm_num)
  exact ⟨ACont,BCont,CCont,a0,bTip,cTip,⟨_,aUV⟩,bUV,cUV⟩

theorem normalized_weight_both_ends {R g l:ℝ} {x:ℝ → Coordinates}
    (lp:0<l) (H:FiniteHairExterior R g l x):
    TwoEndedWeight R
      (fun r=>gramLeading (fromCoordinates g l (x r)))
      (fun r=>gramMix (fromCoordinates g l (x r)) r):=by
  let q:ℝ→Data:=fun r=>fromCoordinates g l (x r)
  have l2:0<l+2:=by linarith
  have dCont:ContinuousOn (fun r=>(q r).d) (Ioi R):=
    (continuous_apply (0:Fin 7)).comp_continuousOn H.continuous
  have lCont:ContinuousOn (fun r=>(q r).L) (Ioi R):=
    (continuous_apply (2:Fin 7)).comp_continuousOn H.continuous
  have pCont:ContinuousOn (fun r=>(q r).P) (Ioi R):=
    (continuous_apply (3:Fin 7)).comp_continuousOn H.continuous
  have lp' (r:ℝ) (hr:R<r):(q r).L≠0:=(H.chart r hr).ell
  have aCont:ContinuousOn (fun r=>gramLeading (q r)) (Ioi R):=by
    unfold gramLeading
    change ContinuousOn (fun r=>2*((q r).d)^2*l*(l+2)/((q r).L)^2) (Ioi R)
    apply ContinuousOn.div (((dCont.pow 2).const_mul 2).mul_const l |>.mul_const (l+2))
      (lCont.pow 2)
    exact fun r hr=>pow_ne_zero 2 (lp' r hr)
  have eCont:ContinuousOn (fun r=>gramMix (q r) r) (Ioi R):=by
    unfold gramMix
    change ContinuousOn (fun r=>(q r).d*l*(q r).P/(r*(q r).L)) (Ioi R)
    exact ((dCont.mul_const l).mul pCont).div (continuousOn_id.mul lCont)
      (fun r hr=>mul_ne_zero (H.radius.trans hr).ne' (lp' r hr))
  obtain ⟨x0,J0,N0,f0,kg0⟩:=H.tip
  let q0:=fromCoordinates g l x0
  have Dt:Tendsto (fun r=>(q r).d) (𝓝[>]R) (𝓝 q0.d):=(tendsto_pi_nhds.mp J0) 0
  have Lt:Tendsto (fun r=>(q r).L) (𝓝[>]R) (𝓝 q0.L):=(tendsto_pi_nhds.mp J0) 2
  have Pt:Tendsto (fun r=>(q r).P) (𝓝[>]R) (𝓝 q0.P):=(tendsto_pi_nhds.mp J0) 3
  have rt:Tendsto (fun r:ℝ=>r) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  have aTip:Tendsto (fun r=>gramLeading (q r)) (𝓝[>]R) (𝓝 (gramLeading q0)):=
    ((((Dt.pow 2).const_mul 2).mul_const l).mul_const (l+2)).div
      (Lt.pow 2) (pow_ne_zero 2 N0.ell)
  have etaTip:Tendsto (fun r=>gramMix (q r) r) (𝓝[>]R) (𝓝 (gramMix q0 R)):=
    ((Dt.mul_const l).mul Pt).div (rt.mul Lt) (mul_ne_zero H.radius.ne' N0.ell)
  have Du:Tendsto (fun r=>(q r).d) atTop (𝓝 1):=by
    simpa [q,fromCoordinates,uvOrigin] using (tendsto_pi_nhds.mp H.uv) 0
  have Lu:Tendsto (fun r=>(q r).L) atTop (𝓝 (l+2)):=by
    simpa [q,fromCoordinates,uvOrigin] using (tendsto_pi_nhds.mp H.uv) 2
  have Pu:Tendsto (fun r=>(q r).P) atTop (𝓝 0):=by
    simpa [q,fromCoordinates,uvOrigin] using (tendsto_pi_nhds.mp H.uv) 3
  have aUV:Tendsto (fun r=>gramLeading (q r)) atTop (𝓝 (2*l*(l+2)/(l+2)^2)):=by
    have J:=((((Du.pow 2).const_mul 2).mul_const l).mul_const (l+2)).div
        (Lu.pow 2) (pow_ne_zero 2 l2.ne')
    convert J using 1 <;> first | rfl | norm_num | (funext r; rfl)
  have etaUV:Tendsto (fun r=>gramMix (q r) r) atTop (𝓝 0):=by
    have J:=((Du.mul_const l).mul Pu).div Lu l2.ne'
    apply (show Tendsto (fun r=>((q r).d*l*(q r).P/(q r).L)*r⁻¹) atTop (𝓝 0) by
      simpa using J.mul (tendsto_inv_atTop_zero (𝕜:=ℝ))).congr'
    filter_upwards with r;unfold gramMix;change _=(q r).d*l*(q r).P/(r*(q r).L);ring
  exact ⟨aCont,eCont,fun r hr=>gramLeading_pos (q r) (H.chart r hr).lapse
      (H.chart r hr).ell lp,
    ⟨_,gramLeading_pos q0 N0.lapse N0.ell lp,aTip⟩,
    ⟨_,by positivity,aUV⟩,⟨_,etaTip⟩,⟨_,etaUV⟩⟩

theorem finite_hair_uniform_potential_bound {R g l:ℝ} {x:ℝ → Coordinates}
    (gp:0<g) (lp:0<l) (H:FiniteHairExterior R g l x):
    ∃ C:ℝ,0≤C ∧ ∀r>R,∀X W:ℂ,
      let q:=fromCoordinates g l (x r);
      -C*quadratic (physicalWeight11 q r) (physicalWeight12 q r) (physicalWeight22 q) X W≤
        quadratic (correctedReference q r).v11 (correctedReference q r).v12
          (correctedReference q r).v22 X W:=by
  have A:=normalized_potential_both_ends gp lp H
  have W:=normalized_weight_both_ends lp H
  obtain ⟨C,hc,B⟩:=global_weighted_potential_lower A W (show 0<2*g by positivity)
  refine ⟨C,hc,?_⟩
  intro r hr X Y
  let q:=fromCoordinates g l (x r)
  exact original_spectral_comparison_from_normalized q r C (H.radius.trans hr)
    (H.speed r hr) (H.chart r hr).ell (H.rho r hr) (B r hr) X Y

#print axioms finite_hair_uniform_potential_bound
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
