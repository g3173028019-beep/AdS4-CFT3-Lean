import AdS4CFT3.ThermalHairHomogeneousLegacyMovingJointUV

/-! # Actual finite-distance joint geometry of the original near-bald family

The same physical envelope also forces joint convergence
at every finite positive areal radius, including approach
to the moving R→1 tip. On a compact middle annulus these
are exactly the continuity requirements of the high-angle
and uniform lower-comparison estimates. This proof uses
the actual on-shell lapse equation and the exact original
normalized geometry; it does not presume a family C²
extension at the common horizon.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale Polar.Flux.DynamicChart.UVScale.Angular
open scoped Topology

theorem finite_radius_BF_unweight
    {X:Type*} {L:Filter X} {r P:X→ℝ} {r0 e:ℝ}
    (rp:0<r0) (R:Tendsto r L (𝓝 r0))
    (W:Tendsto (fun w=>r w^e*P w) L (𝓝 0)):
    Tendsto P L (𝓝 0):=by
  have T:Tendsto (fun w=>r w^e) L (𝓝 (r0^e)):=
    (Real.continuousAt_rpow_const r0 e (Or.inl rp.ne')).tendsto.comp R
  apply (show Tendsto (fun w=>(r w^e*P w)/(r w^e)) L (𝓝 0) by
    simpa [Pi.div_def] using W.div T (Real.rpow_pos_of_pos rp e).ne').congr'
  filter_upwards [R.eventually (Ioi_mem_nhds rp)] with w rw
  exact mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos rw e).ne'

def baldFiniteCoordinates (r:ℝ):Coordinates:=![1,1-(r⁻¹)^2,2,0,0,(r⁻¹)^2,-(9/4)]

theorem original_quartic_moving_finite_limit
    {R δ:ℝ→ℝ} {b γ lam μ h r0:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (gp:0≤γ) (r0p:0<r0)
    (D:Tendsto δ (𝓝 b) (𝓝 0))
    (E:∀ᶠ s in 𝓝 b,ActualQuarticWeightedEnvelope R γ h m χ φ mom s (δ s))
    {L:Filter (ℝ×ℝ)} (fr:Tendsto (Prod.fst:ℝ×ℝ→ℝ) L (𝓝 b))
    (RT:Tendsto (movingPhysicalRadius (movingLegacyQuartic R γ lam μ h m χ φ)) L (𝓝 r0))
    (ext:∀ᶠ w:ℝ×ℝ in L,0<w.2):
    Tendsto (movingZeroAngleCoordinates (movingLegacyQuartic R γ lam μ h m χ φ))
      L (𝓝 (baldFiniteCoordinates r0)):=by
  let A:=movingLegacyQuartic R γ lam μ h m χ φ
  let r:=movingPhysicalRadius A
  let x:=movingZeroAngleCoordinates A
  let M:=fun w:ℝ×ℝ=>m (w.1,r w)/r w
  let φr:=fun w:ℝ×ℝ=>φ (w.1,r w)
  let Δ:=δ ∘ (Prod.fst:ℝ×ℝ→ℝ)
  have Y:Tendsto Δ L (𝓝 0):=D.comp fr
  have NE:=fr.eventually E
  have hr:∀ᶠ w in L,R w.1<r w:=by
    filter_upwards [ext] with w ht
    change R w.1<R w.1+w.2
    linarith
  have rp:∀ᶠ w in L,0<r w:=RT.eventually (Ioi_mem_nhds r0p)
  have m0:Tendsto M L (𝓝 0):=by
    apply tendsto_zero_of_eventually_abs_bound Y
    filter_upwards [NE,hr] with w H rw
    exact H.mass _ rw
  have pW:Tendsto (fun w=>r w^(3/8:ℝ)*x w 3) L (𝓝 0):=by
    apply tendsto_zero_of_eventually_abs_bound Y
    filter_upwards [NE,hr] with w H rw
    exact H.gradStrong _ rw
  have qW:Tendsto (fun w=>r w^(3/8:ℝ)*x w 4) L (𝓝 0):=by
    apply tendsto_zero_of_eventually_abs_bound Y
    filter_upwards [NE,hr] with w H rw
    exact H.forceStrong _ rw
  have fW:Tendsto (fun w=>r w^(11/8:ℝ)*φr w) L (𝓝 0):=by
    apply tendsto_zero_of_eventually_abs_bound Y
    filter_upwards [NE,hr] with w H rw
    exact H.valueStrong _ rw
  have p0:=finite_radius_BF_unweight r0p RT pW
  have q0:=finite_radius_BF_unweight r0p RT qW
  have φ0:=finite_radius_BF_unweight r0p RT fW
  have ρ0: Tendsto (fun w=>(r w)⁻¹^2) L (𝓝 ((r0⁻¹)^2)):=(RT.inv₀ r0p.ne').pow 2
  have Dbound:∀ᶠ w in L,0≤1-x w 0∧1-x w 0≤γ*(Δ w)^2/(2*r w^2):=by
    filter_upwards [NE,hr] with w H rw
    exact original_quartic_lapse_uniform_estimate H.onShell gp H.lapseUV H.grad _ rw
  have d0:Tendsto (fun w=>1-x w 0) L (𝓝 0):=by
    have Q:Tendsto (fun w=>γ*(Δ w)^2/(2*r w^2)) L (𝓝 0):=by
      have H:=((Y.pow 2).const_mul γ).div ((RT.pow 2).const_mul 2) (by positivity:2*r0^2≠0)
      simpa [Pi.div_def,r] using H
    apply tendsto_zero_of_eventually_abs_bound Q
    filter_upwards [Dbound] with w H
    simpa only [abs_of_nonneg H.1] using H.2
  have d1:Tendsto (fun w=>x w 0) L (𝓝 1):=by
    apply (show Tendsto (fun w=>1-(1-x w 0)) L (𝓝 1) by
      have H:=d0.const_sub (1:ℝ)
      rw [sub_zero] at H
      exact H).congr'
    exact Eventually.of_forall fun _=>by ring
  have Fform:∀ᶠ w in L,x w 1=x w 0*(1-(1+2*M w)*(r w)⁻¹^2):=by
    filter_upwards [rp] with w pr
    have E:=(original_quartic_normalized_geometry (R w.1) γ lam μ w.1 h m χ φ pr.ne').1
    change (legacyQuarticProblem (R w.1) γ lam μ w.1 h m χ φ).s (r w)/(r w)^2=
      (legacyQuarticProblem (R w.1) γ lam μ w.1 h m χ φ).d (r w)*(1-(1+2*(m (w.1,r w)/r w))*(r w)⁻¹^2)
    rw [show 2*(m (w.1,r w)/r w)=2*m (w.1,r w)/r w by ring]
    exact E
  have F1:Tendsto (fun w=>x w 1) L (𝓝 (1-(r0⁻¹)^2)):=by
    apply (show Tendsto (fun w=>x w 0*(1-(1+2*M w)*(r w)⁻¹^2)) L (𝓝 (1-(r0⁻¹)^2)) by
      simpa using d1.mul ((((m0.const_mul 2).const_add 1).mul ρ0).const_sub 1)).congr'
    exact Fform.mono (fun _ h=>h.symm)
  have V0:Tendsto (fun w=>r w^2*qBFPotential h (φr w)) L (𝓝 0):=by
    have v:Tendsto (fun w=>qBFPotential h (φr w)) L (𝓝 0):=by
      simpa [qBFPotential] using ((φ0.pow 2).const_mul (-(9/8):ℝ)).add ((φ0.pow 4).const_mul (h/4))
    simpa using (RT.pow 2).mul v
  have Lform:∀ᶠ w in L,x w 2=x w 0*(2+6*M w-2*γ*r w^2*qBFPotential h (φr w))+γ*(x w 3)^2*x w 1:=by
    filter_upwards [rp,Fform] with w pr Fw
    have E:=(original_quartic_normalized_geometry (R w.1) γ lam μ w.1 h m χ φ pr.ne').2
    change r w*(A w.1).Z (r w)-2*(A w.1).s (r w)+0*(A w.1).d (r w)=_
    rw [zero_mul,add_zero,Fw]
    change r w*(A w.1).Z (r w)-2*(A w.1).s (r w)=
      (A w.1).d (r w)*(2+6*(m (w.1,r w)/r w)-2*γ*r w^2*qBFPotential h (φ (w.1,r w)))+
      γ*(r w^2*(A w.1).p (r w))^2*((A w.1).d (r w)*(1-(1+2*(m (w.1,r w)/r w))*(r w)⁻¹^2))
    rw [show 6*(m (w.1,r w)/r w)=6*m (w.1,r w)/r w by ring,show 2*(m (w.1,r w)/r w)=2*m (w.1,r w)/r w by ring]
    exact E
  have L1:Tendsto (fun w=>x w 2) L (𝓝 2):=by
    apply (show Tendsto (fun w=>x w 0*(2+6*M w-(2*γ)*(r w^2*qBFPotential h (φr w)))+γ*(x w 3)^2*x w 1) L (𝓝 2) by
      simpa using (d1.mul (((m0.const_mul 6).const_add 2).sub (V0.const_mul (2*γ)))).add (((p0.pow 2).const_mul γ).mul F1)).congr'
    filter_upwards [Lform] with w H
    rw [H]
    ring
  have mass0:Tendsto (fun w=>x w 6) L (𝓝 (-(9/4):ℝ)):=by
    change Tendsto (fun w=>qBFQuarticCurvature h (φr w)) L (𝓝 (-(9/4):ℝ))
    simpa [qBFQuarticCurvature] using ((φ0.pow 2).const_mul (3*h)).const_add (-(9/4):ℝ)
  apply tendsto_pi_nhds.mpr
  intro i;fin_cases i
  · exact d1
  · exact F1
  · exact L1
  · exact p0
  · exact q0
  · exact ρ0
  · exact mass0

theorem original_quartic_annular_joint_continuity
    {R δ:ℝ→ℝ} {b γ lam μ h:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (gp:0≤γ) (Rc:ContinuousAt R b) (Rb:R b=1)
    (D:Tendsto δ (𝓝 b) (𝓝 0))
    (E:∀ᶠ s in 𝓝 b,ActualQuarticWeightedEnvelope R γ h m χ φ mom s (δ s)):
    ∀t>0,ContinuousAt (movingZeroAngleCoordinates (movingLegacyQuartic R γ lam μ h m χ φ)) (b,t):=by
  intro t tp
  let A:=movingLegacyQuartic R γ lam μ h m χ φ
  let x:=movingZeroAngleCoordinates A
  have fr:Tendsto (Prod.fst:ℝ×ℝ→ℝ) (𝓝 (b,t)) (𝓝 b):=continuous_fst.continuousAt
  have RT:Tendsto (movingPhysicalRadius A) (𝓝 (b,t)) (𝓝 (1+t)):=by
    change Tendsto (fun w:ℝ×ℝ=>R w.1+w.2) (𝓝 (b,t)) (𝓝 (1+t))
    have C:=Rc.tendsto.comp fr
    rw [Rb] at C
    simpa only [Function.comp_apply] using C.add (continuous_snd.continuousAt:Tendsto (Prod.snd:ℝ×ℝ→ℝ) (𝓝 (b,t)) (𝓝 t))
  have ext:∀ᶠ w:ℝ×ℝ in 𝓝 (b,t),0<w.2:=
    (continuous_snd.continuousAt:Tendsto (Prod.snd:ℝ×ℝ→ℝ) (𝓝 (b,t)) (𝓝 t)).eventually (Ioi_mem_nhds tp)
  have H:=original_quartic_moving_finite_limit gp (by positivity:0<1+t) D E fr RT ext
  have eq:x (b,t)=baldFiniteCoordinates (1+t):=
    tendsto_nhds_unique ((tendsto_pure_pure x (b,t)).mono_right (pure_le_nhds _)) (H.mono_left (pure_le_nhds _))
  change Tendsto x (𝓝 (b,t)) (𝓝 (x (b,t)))
  rw [eq]
  exact H

theorem original_quartic_moving_tip_coordinate_limit
    {R δ:ℝ→ℝ} {b γ lam μ h:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (gp:0≤γ) (Rc:ContinuousAt R b) (Rb:R b=1)
    (D:Tendsto δ (𝓝 b) (𝓝 0))
    (E:∀ᶠ s in 𝓝 b,ActualQuarticWeightedEnvelope R γ h m χ φ mom s (δ s)):
    Tendsto (movingZeroAngleCoordinates (movingLegacyQuartic R γ lam μ h m χ φ))
      (𝓝 b ×ˢ 𝓝[>](0:ℝ)) (𝓝 (baldFiniteCoordinates 1)):=by
  let A:=movingLegacyQuartic R γ lam μ h m χ φ
  have RT:=moving_physical_radius_joint_tip (P:=A) Rc
  change Tendsto (movingPhysicalRadius A) (𝓝 b ×ˢ 𝓝[>](0:ℝ)) (𝓝 (R b)) at RT
  rw [Rb] at RT
  exact original_quartic_moving_finite_limit gp zero_lt_one D E tendsto_fst RT
    (tendsto_snd.eventually (self_mem_nhdsWithin:Ioi (0:ℝ)∈𝓝[>] (0:ℝ)))

#print axioms original_quartic_annular_joint_continuity
#print axioms original_quartic_moving_tip_coordinate_limit
end AdS4CFT3.Scalar.Thermal.Homogeneous

