import AdS4CFT3.ThermalHairPolarDynamicRobinReference
import AdS4CFT3.ThermalHairPolarDynamicRobinFaceBound
import AdS4CFT3.ThermalHairPolarDynamicRobinMixedExact
import AdS4CFT3.ThermalHairPolarDynamicRobinCutoffJetContinuity
import AdS4CFT3.ThermalHairPolarDynamicFiniteHairGlobalPotential

/-!
# Full real Robin finite-hair exterior: uniform potential lower comparison

The supported running inverse-log shift changes only the scalar
and mixed potential. Its true derivative in the finite transition
region is used rather than its UV asymptotic formula. Near the
horizon the correction vanishes identically; at infinity the
exact eight-coordinate BF face estimate and the cubic mixing
identity control the two shifted entries. Thus the potential
comparison uses the same positive physical spectral weight
and compact interior argument as the Dirichlet sector.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology

def robinNormalizedMixed (q:Data) (r theta:ℝ):ℝ:=r*q.F*robinV12 q theta
def robinNormalizedScalar (q:Data) (r theta tau:ℝ):ℝ:=q.F*r^2*robinV22scaleJet q theta tau

theorem robin_normalized_quadratic (q:Data) (r theta tau:ℝ)
    (rn:r≠0) (h:q.rho=(r⁻¹)^2) (X W:ℂ):
    (r^2*q.F)*quadratic (robinReference q r theta tau).v11
      (robinReference q r theta tau).v12 (robinReference q r theta tau).v22 X W=
    twoPotential (normalizedGrav q) (robinNormalizedMixed q r theta)
      (robinNormalizedScalar q r theta tau) X ((r:ℂ)*W):=by
  obtain ⟨a,b,c⟩:=robin_reference_exact q r theta tau rn h
  rw [a,b,c]
  unfold quadratic twoPotential normalizedGrav robinNormalizedMixed robinNormalizedScalar
  simp only [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.conj_re,Complex.conj_im,zero_mul,mul_zero,sub_zero,add_zero]
  field_simp [rn] <;> ring

theorem robin_comparison_from_normalized (q:Data) (r theta tau C:ℝ)
    (rp:0<r) (fp:0<q.F) (ln:q.L≠0) (h:q.rho=(r⁻¹)^2)
    (B:∀X Y:ℂ,-C*(gramLeading q*normSq X+2*q.gamma*normSq (Y+(gramMix q r:ℂ)*X))≤
      twoPotential (normalizedGrav q) (robinNormalizedMixed q r theta)
        (robinNormalizedScalar q r theta tau) X Y):
    ∀X W:ℂ,-C*quadratic (physicalWeight11 q r) (physicalWeight12 q r) (physicalWeight22 q) X W≤
      quadratic (robinReference q r theta tau).v11 (robinReference q r theta tau).v12
        (robinReference q r theta tau).v22 X W:=by
  intro X W
  have j:=B X ((r:ℂ)*W)
  rw [←robin_normalized_quadratic q r theta tau rp.ne' h X W,
    ←normalized_spectral_weight_exact q r rp.ne' fp.ne' ln h X W] at j
  apply le_of_mul_le_mul_left _ (mul_pos (sq_pos_of_pos rp) fp)
  nlinarith

theorem robin_mixed_continuous_exterior {R g l:ℝ} {x:ℝ → Coordinates} {theta:ℝ→ℝ}
    (H:FiniteHairExterior R g l x) (HC:ContinuousOn theta (Ioi R)):
    ContinuousOn (fun r=>robinNormalizedMixed (fromCoordinates g l (x r)) r (theta r)) (Ioi R):=by
  let q:ℝ→Data:=fun r=>fromCoordinates g l (x r)
  have dc:ContinuousOn (fun r=>(q r).d) (Ioi R):=(continuous_apply (0:Fin 7)).comp_continuousOn H.continuous
  have fc:ContinuousOn (fun r=>(q r).F) (Ioi R):=(continuous_apply (1:Fin 7)).comp_continuousOn H.continuous
  have lc:ContinuousOn (fun r=>(q r).L) (Ioi R):=(continuous_apply (2:Fin 7)).comp_continuousOn H.continuous
  have pc:ContinuousOn (fun r=>(q r).P) (Ioi R):=(continuous_apply (3:Fin 7)).comp_continuousOn H.continuous
  have rc:ContinuousOn (fun r=>(q r).rho) (Ioi R):=(continuous_apply (5:Fin 7)).comp_continuousOn H.continuous
  have exc:ContinuousOn (fun r=>E (q r)) (Ioi R):=lc.sub (dc.mul_const l)
  have tc:ContinuousOn (fun r=>T (q r)) (Ioi R):=
    lc.add ((fc.const_mul (2*g)).mul (pc.pow 2))
  have l2:l+2≠0:=by
    have h:=H.chart (R+1) (lt_add_one R)
    exact h.angular
  have zc:ContinuousOn (fun r=>scalarShiftMixCoeff (q r)) (Ioi R):=by
    have A:=((fc.const_mul 2).add (rc.mul exc)).div (lc.mul tc)
      (fun r hr=>mul_ne_zero (H.chart r hr).ell (H.chart r hr).total)
    have B:=(rc.mul_const l).div (lc.mul_const (l+2))
      (fun r hr=>mul_ne_zero (H.chart r hr).ell l2)
    convert (dc.mul_const (g*l)).mul (A.add B) using 1
    funext r
    dsimp [scalarShiftMixCoeff,q,fromCoordinates]
    ring
  have bc:ContinuousOn (fun r=>correctedV12 (q r)) (Ioi R):=by
    intro r hr
    have s:ContDiffAt ℝ 1 (fun y=>correctedV12 (fromCoordinates g l y)) (x r):=
      (regular_normalized_potentials g l (x r) (H.chart r hr)).2.1
    exact s.continuousAt.comp_continuousWithinAt (H.continuous r hr)
  have d:ContinuousOn (fun r=>robinBhat (q r) (theta r)) (Ioi R):=(fc.const_mul (-2*g)).mul HC
  have C:ContinuousOn (fun r=>r*(q r).F*(correctedV12 (q r)+
      robinBhat (q r) (theta r)*(q r).P^3*scalarShiftMixCoeff (q r))) (Ioi R):=
    (continuousOn_id.mul fc).mul (bc.add ((d.mul (pc.pow 3)).mul zc))
  apply C.congr
  intro r hr
  change r*(q r).F*robinV12 (q r) (theta r)=_
  have N:=H.chart r hr
  rw [robin_mixed_exact_difference (q r) (theta r) N.lapse N.speed N.ell N.coupling N.angular N.total]

theorem robin_scalar_path_continuous {R g l:ℝ} {y:ℝ → RobinCoordinates}
    (Y:ContinuousOn y (Ioi R))
    (N:∀r>R,Nondegenerate (fromCoordinates g l (y r).1)):
    ContinuousOn (robinCoordinateScalar g l ∘ y) (Ioi R):=by
  intro r hr
  have C:ContinuousAt (robinCoordinateScalar g l) (y r):=
    (robin_scalar_smooth g l (y r) (N r hr)).continuousAt
  exact ContinuousAt.comp_continuousWithinAt (f:=y) C (Y r hr)

theorem robin_scalar_continuous_exterior {R g l:ℝ} {x:ℝ → Coordinates} {theta tau:ℝ→ℝ}
    (H:FiniteHairExterior R g l x) (HC:ContinuousOn theta (Ioi R))
    (TC:ContinuousOn tau (Ioi R)):
    ContinuousOn (fun r=>robinNormalizedScalar (fromCoordinates g l (x r)) r (theta r) (tau r)) (Ioi R):=by
  let q:ℝ→Data:=fun r=>fromCoordinates g l (x r)
  have fc:ContinuousOn (fun r=>(q r).F) (Ioi R):=(continuous_apply (1:Fin 7)).comp_continuousOn H.continuous
  have pc:ContinuousOn (fun r:ℝ=>((x r,theta r):RobinCoordinates)) (Ioi R):=H.continuous.prodMk HC
  have sc:ContinuousOn (fun r=>robinV22scaled (q r) (theta r)) (Ioi R):=
    robin_scalar_path_continuous (g:=g) (l:=l) (y:=fun r:ℝ=>(x r,theta r)) pc (fun r hr=>H.chart r hr)
  have ec:ContinuousOn (fun r=> -2*g*(q r).F*(tau r+(theta r)^2)) (Ioi R):=
    (fc.const_mul (-2*g)).mul (TC.add (HC.pow 2))
  have C:ContinuousOn (fun r=>(q r).F*r^2*(robinV22scaled (q r) (theta r)+
      (-2*g)*(q r).F*(tau r+(theta r)^2))) (Ioi R):=
    (fc.mul (continuousOn_id.pow 2)).mul (sc.add ec)
  apply C.congr
  intro r hr
  unfold robinNormalizedScalar robinV22scaleJet robinBhatJet robinBhatDot
  change (q r).F*r^2*(robinV22scaled (q r) (theta r)+
    (-2*g*FDot (q r)*theta r-2*g*(q r).F*tau r)-
    (-2*g*FDot (q r)*theta r+2*g*(q r).F*(theta r)^2))=_
  ring

theorem robin_potential_both_ends {R g l μ κ a:ℝ} {x:ℝ → Coordinates}
    (gp:0<g) (lp:0<l) (H:FiniteHairExterior R g l x)
    (mp:0<μ) (ra:R<a) (cut:∀r≥a,0<robinEll μ κ r):
    TwoEndedPotential R
      (fun r=>normalizedGrav (fromCoordinates g l (x r)))
      (fun r=>robinNormalizedMixed (fromCoordinates g l (x r)) r (robinTheta μ κ a r))
      (fun r=>robinNormalizedScalar (fromCoordinates g l (x r)) r (robinTheta μ κ a r)
        (robinTau μ κ a r)):=by
  let q:ℝ→Data:=fun r=>fromCoordinates g l (x r)
  let theta:=robinTheta μ κ a
  let tau:=robinTau μ κ a
  have Old:=normalized_potential_both_ends gp lp H
  have l2:0<l+2:=by linarith
  have thetaC:ContinuousOn theta (Ioi R):=fun r hr=>
    (robinTheta_C1_exterior H.radius mp cut r hr).continuousAt.continuousWithinAt
  have tauC:ContinuousOn tau (Ioi R):=robinTau_continuous_exterior H.radius mp cut
  have Bcont:=robin_mixed_continuous_exterior H thetaC
  have Ccont:=robin_scalar_continuous_exterior H thetaC tauC
  have Btip:Tendsto (fun r=>robinNormalizedMixed (q r) r (theta r)) (𝓝[>]R) (𝓝 0):=by
    apply Old.bTip.congr'
    filter_upwards [Ioo_mem_nhdsGT ra] with r hr
    have z:theta r=0:=robinTheta_zero_below hr.2.le
    unfold robinNormalizedMixed normalizedMixed
    rw [z,(robin_zero_shift (q r)).2]
  have Ctip:Tendsto (fun r=>robinNormalizedScalar (q r) r (theta r) (tau r)) (𝓝[>]R) (𝓝 0):=by
    apply Old.cTip.congr'
    filter_upwards [Ioo_mem_nhdsGT ra] with r hr
    have z:theta r=0:=robinTheta_zero_below hr.2.le
    have w:tau r=0:=robinTau_zero_below hr.2
    unfold robinNormalizedScalar normalizedScalar
    rw [z,w,(robin_zero_shift (q r)).1]
  have Fuv:Tendsto (fun r=>(q r).F) atTop (𝓝 1):=by
    simpa [q,fromCoordinates,uvOrigin] using (tendsto_pi_nhds.mp H.uv) 1
  have thetaUV:Tendsto theta atTop (𝓝 0):=robinTheta_atTop mp
  have rhoUV:∀ᶠ r in atTop,x r 5=(r⁻¹)^2:=(eventually_gt_atTop R).mono fun r hr=>H.rho r hr
  have Buv0:=robin_mixed_UV_limit gp.ne' lp.ne' l2.ne' H.uv thetaUV rhoUV H.cubicP H.cubicPQ
  have Buv:Tendsto (fun r=>robinNormalizedMixed (q r) r (theta r)) atTop (𝓝 0):=by
    apply (show Tendsto (fun r=>(q r).F*(r*robinV12 (q r) (theta r))) atTop (𝓝 0) by
      simpa using Fuv.mul Buv0).congr'
    filter_upwards with r;unfold robinNormalizedMixed;ring
  obtain ⟨C,C1,F,M⟩:=H.transverse
  have pos:∀ᶠ r in atTop,0<x r 5:=by
    filter_upwards [rhoUV,eventually_gt_atTop (0:ℝ)] with r h p;rw [h];positivity
  obtain ⟨K,k,B⟩:=robin_scalar_UV_bounded gp.ne' lp.ne' l2.ne' H.uv thetaUV C1 pos F M
  have Cuv:∃ K:ℝ,0≤K ∧ ∀ᶠ r in atTop,‖robinNormalizedScalar (q r) r (theta r) (tau r)‖≤K:=by
    refine ⟨2*K,by positivity,?_⟩
    filter_upwards [B,rhoUV,Fuv.norm.eventually (Iio_mem_nhds (by norm_num:‖(1:ℝ)‖<2)),
      eventually_gt_atTop (0:ℝ),eventually_gt_atTop (a+1)] with r b h f rp rap
    have j:tau r=-(theta r)^2:=robinTau_uv_eq rp mp cut rap
    have e:robinNormalizedScalar (q r) r (theta r) (tau r)=
      (q r).F*(robinV22scaled (q r) (theta r)/x r 5):=by
      unfold robinNormalizedScalar
      rw [j,robin_V22scale_uv,h]
      field_simp [rp.ne'] <;> ring
    rw [e,norm_mul]
    exact mul_le_mul f.le b (norm_nonneg _) (by norm_num)
  exact ⟨Old.aCont,Bcont,Ccont,Old.aTip,Btip,Ctip,Old.aUV,Buv,Cuv⟩

theorem finite_hair_robin_uniform_potential_bound {R g l μ κ a:ℝ} {x:ℝ → Coordinates}
    (gp:0<g) (lp:0<l) (H:FiniteHairExterior R g l x)
    (mp:0<μ) (ra:R<a) (cut:∀r≥a,0<robinEll μ κ r):
    ∃ C:ℝ,0≤C ∧ ∀r>R,∀X W:ℂ,
      let q:=fromCoordinates g l (x r);
      -C*quadratic (physicalWeight11 q r) (physicalWeight12 q r) (physicalWeight22 q) X W≤
        quadratic (robinReference q r (robinTheta μ κ a r) (robinTau μ κ a r)).v11
          (robinReference q r (robinTheta μ κ a r) (robinTau μ κ a r)).v12
          (robinReference q r (robinTheta μ κ a r) (robinTau μ κ a r)).v22 X W:=by
  have A:=robin_potential_both_ends gp lp H mp ra cut
  have W:=normalized_weight_both_ends lp H
  obtain ⟨C,hc,B⟩:=global_weighted_potential_lower A W (show 0<2*g by positivity)
  refine ⟨C,hc,?_⟩
  intro r hr X Y
  exact robin_comparison_from_normalized (fromCoordinates g l (x r)) r
    (robinTheta μ κ a r) (robinTau μ κ a r) C (H.radius.trans hr)
    (H.speed r hr) (H.chart r hr).ell (H.rho r hr) (B r hr) X Y

#print axioms finite_hair_robin_uniform_potential_bound
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
