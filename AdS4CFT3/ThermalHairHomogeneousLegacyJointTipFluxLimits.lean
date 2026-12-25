import AdS4CFT3.ThermalHairHomogeneousLegacyTipFluxJets
import AdS4CFT3.ThermalHairHomogeneousLegacyMovingFiniteGeometry

/-! # Joint limits of genuine first-order physical KG flux jets at the tip

At the moving R→1 near-bald tip, the compact original
weighted profile supplies d→1, S→0, φ,p,b→0, M→−9/4.
The exact regular flux slopes from the nonlinear equations
therefore have joint f,f'→0 and g→2,g'→10. The finite
denominator slope and the two vanishing numerator jets
are the inputs to the true uniform quotient derivative
estimate, with no assumption of joint continuity of p'.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale Polar.Flux.DynamicChart.UVScale.Angular
open scoped Topology

def movingTipFluxF (R:ℝ→ℝ) (h:ℝ) (χ φ:QBFArealChart→ℝ) (s t:ℝ):ℝ:=
  tipFluxF (qBFMetricLapse χ s) (fun r=>qBFQuarticForce h (φ (s,r))) (R s+t)

def movingTipFluxFPrime (R:ℝ→ℝ) (γ h:ℝ) (χ φ:QBFArealChart→ℝ) (s t:ℝ):ℝ:=
  tipFluxFPrime γ (qBFMetricLapse χ s) (deriv (qBFFamilySlice φ s))
    (fun r=>qBFQuarticForce h (φ (s,r))) (fun r=>qBFQuarticCurvature h (φ (s,r))) (R s+t)

def movingTipFluxG (R:ℝ→ℝ) (γ h:ℝ) (m χ φ:QBFArealChart→ℝ) (s t:ℝ):ℝ:=
  tipFluxG γ (qBFMetricLapse χ s) (qBFMetricBlack m s) (fun r=>qBFPotential h (φ (s,r))) (R s+t)

def movingTipFluxGPrime (R:ℝ→ℝ) (γ h:ℝ) (m χ φ:QBFArealChart→ℝ) (s t:ℝ):ℝ:=
  tipFluxGPrime γ (qBFMetricLapse χ s) (qBFMetricBlack m s) (fun r=>qBFPotential h (φ (s,r)))
    (fun r=>qBFQuarticForce h (φ (s,r))) (deriv (qBFFamilySlice φ s)) (R s+t)

structure ActualTipFluxJointLimits (R:ℝ→ℝ) (b γ h:ℝ) (m χ φ:QBFArealChart→ℝ):Prop where
  f : Tendsto (fun w:ℝ×ℝ=>movingTipFluxF R h χ φ w.1 w.2) (𝓝 b ×ˢ 𝓝[>](0:ℝ)) (𝓝 0)
  fPrime : Tendsto (fun w:ℝ×ℝ=>movingTipFluxFPrime R γ h χ φ w.1 w.2) (𝓝 b ×ˢ 𝓝[>](0:ℝ)) (𝓝 0)
  g : Tendsto (fun w:ℝ×ℝ=>movingTipFluxG R γ h m χ φ w.1 w.2) (𝓝 b ×ˢ 𝓝[>](0:ℝ)) (𝓝 2)
  gPrime : Tendsto (fun w:ℝ×ℝ=>movingTipFluxGPrime R γ h m χ φ w.1 w.2) (𝓝 b ×ˢ 𝓝[>](0:ℝ)) (𝓝 10)

theorem original_quartic_actual_joint_tip_flux_limits
    {R δ:ℝ→ℝ} {b γ h:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (gp:0≤γ) (Rc:ContinuousAt R b) (Rb:R b=1)
    (D:Tendsto δ (𝓝 b) (𝓝 0))
    (E:∀ᶠ s in 𝓝 b,ActualQuarticWeightedEnvelope R γ h m χ φ mom s (δ s)):
    ActualTipFluxJointLimits R b γ h m χ φ:=by
  let A:=movingLegacyQuartic R γ 1 1 h m χ φ
  let L:Filter (ℝ×ℝ):=𝓝 b ×ˢ 𝓝[>](0:ℝ)
  let r:=movingPhysicalRadius A
  let x:=movingZeroAngleCoordinates A
  let S:=fun w:ℝ×ℝ=>(A w.1).s (r w)
  let d:=fun w:ℝ×ℝ=>(A w.1).d (r w)
  let p:=fun w:ℝ×ℝ=>(A w.1).p (r w)
  let f:=fun w:ℝ×ℝ=>φ (w.1,r w)
  let F:=fun w:ℝ×ℝ=>(A w.1).b (r w)
  let M:=fun w:ℝ×ℝ=>(A w.1).M (r w)
  let V:=fun w:ℝ×ℝ=>qBFPotential h (f w)
  have T:=moving_physical_radius_joint_tip (P:=A) Rc
  change Tendsto r L (𝓝 (R b)) at T
  rw [Rb] at T
  have H:=original_quartic_moving_tip_coordinate_limit (lam:=1) (μ:=1) gp Rc Rb D E
  have J:=tendsto_pi_nhds.mp H
  have d0:Tendsto d L (𝓝 1):=J 0
  have F0:Tendsto (fun w=>x w 1) L (𝓝 0):=by simpa [x,baldFiniteCoordinates] using J 1
  have pW:Tendsto (fun w=>x w 3) L (𝓝 0):=J 3
  have qW:Tendsto (fun w=>x w 4) L (𝓝 0):=J 4
  have m0:Tendsto M L (𝓝 (-(9/4):ℝ)):=J 6
  have rp:∀ᶠ w in L,0<r w:=T.eventually (Ioi_mem_nhds zero_lt_one)
  have s0:Tendsto S L (𝓝 0):=by
    apply (show Tendsto (fun w=>r w^2*x w 1) L (𝓝 0) by simpa using (T.pow 2).mul F0).congr'
    filter_upwards [rp] with w pr
    change r w^2*((A w.1).s (r w)/(r w)^2)=(A w.1).s (r w)
    field_simp [pr.ne']
  have p0:Tendsto p L (𝓝 0):=by
    apply (show Tendsto (fun w=>x w 3/(r w)^2) L (𝓝 0) by simpa [Pi.div_def] using pW.div (T.pow 2) (by norm_num:(1:ℝ)^2≠0)).congr'
    filter_upwards [rp] with w pr
    change (r w^2*(A w.1).p (r w))/(r w)^2=(A w.1).p (r w)
    field_simp [pr.ne']
  have b0:Tendsto F L (𝓝 0):=by
    apply (show Tendsto (fun w=>x w 4/r w) L (𝓝 0) by simpa [Pi.div_def] using qW.div T one_ne_zero).congr'
    filter_upwards [rp] with w pr
    change r w*(A w.1).b (r w)/r w=(A w.1).b (r w)
    field_simp [pr.ne']
  have fr:Tendsto (Prod.fst:ℝ×ℝ→ℝ) L (𝓝 b):=tendsto_fst
  have near:∀ᶠ w in L,R w.1<r w:=by
    filter_upwards [tendsto_snd.eventually (self_mem_nhdsWithin:Ioi (0:ℝ)∈𝓝[>] (0:ℝ))] with w ht
    change R w.1<R w.1+w.2
    linarith
  have fW:Tendsto (fun w=>r w^(11/8:ℝ)*f w) L (𝓝 0):=by
    apply tendsto_zero_of_eventually_abs_bound (D.comp fr)
    filter_upwards [fr.eventually E,near] with w E hr
    exact E.valueStrong _ hr
  have f0:=finite_radius_BF_unweight zero_lt_one T fW
  have v0:Tendsto V L (𝓝 0):=by
    simpa [V,qBFPotential] using ((f0.pow 2).const_mul (-(9/8):ℝ)).add ((f0.pow 4).const_mul (h/4))
  have inv0:Tendsto (fun w=>(r w)⁻¹) L (𝓝 1):=by simpa using T.inv₀ one_ne_zero
  let drive:=fun w=>3*r w-1/r w-2*γ*r w*V w
  have drive0:Tendsto drive L (𝓝 2):=by
    convert ((T.const_mul 3).sub inv0).sub (((T.mul v0).const_mul (2*γ))) using 1
    · funext w
      dsimp [drive];ring
    · norm_num
  let driveP:=fun w=>3+1/(r w)^2-2*γ*V w-2*γ*r w*F w*p w
  have driveP0:Tendsto driveP L (𝓝 4):=by
    convert ((((inv0.pow 2).const_add 3).sub (v0.const_mul (2*γ))).sub ((((T.mul b0).mul p0).const_mul (2*γ)))) using 1
    · funext w
      dsimp [driveP]
      ring
    · norm_num
  have dP:Tendsto (fun w=>γ*r w*d w*(p w)^2) L (𝓝 0):=by
    simpa using (((T.const_mul γ).mul d0).mul (p0.pow 2))
  have SP:Tendsto (fun w=>d w*drive w-S w/r w) L (𝓝 2):=by
    simpa [Pi.div_def] using (d0.mul drive0).sub (s0.div T one_ne_zero)
  refine ⟨?_,?_,?_,?_⟩
  · change Tendsto (fun w=>r w^2*d w*F w) L (𝓝 0)
    simpa using ((T.pow 2).mul d0).mul b0
  · change Tendsto (fun w=>2*r w*d w*F w+r w^2*(γ*r w*d w*(p w)^2)*F w+r w^2*d w*M w*p w) L (𝓝 0)
    simpa using ((((T.const_mul 2).mul d0).mul b0).add (((T.pow 2).mul dP).mul b0)).add ((((T.pow 2).mul d0).mul m0).mul p0)
  · change Tendsto (fun w=>r w*S w+r w^2*d w*drive w) L (𝓝 2)
    simpa using (T.mul s0).add (((T.pow 2).mul d0).mul drive0)
  · change Tendsto (fun w=>S w+r w*(d w*drive w-S w/r w)+2*r w*d w*drive w+
      r w^2*(γ*r w*d w*(p w)^2)*drive w+r w^2*d w*driveP w) L (𝓝 10)
    convert (((s0.add (T.mul SP)).add (((T.const_mul 2).mul d0).mul drive0)).add (((T.pow 2).mul dP).mul drive0)).add (((T.pow 2).mul d0).mul driveP0) using 1
    norm_num

#print axioms original_quartic_actual_joint_tip_flux_limits
end AdS4CFT3.Scalar.Thermal.Homogeneous

