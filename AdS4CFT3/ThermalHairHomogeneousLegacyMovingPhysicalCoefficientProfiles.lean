import AdS4CFT3.ThermalHairHomogeneousLegacyMovingPhysicalOpenProfiles
import AdS4CFT3.ThermalHairHomogeneousLegacyJointTipSpeedCoefficients

/-! The true original moving physical metric and matter tip limits. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale Polar.Flux.DynamicChart.UVScale.Angular Polar.Frequency
open scoped Topology

theorem original_moving_metric_tip_profile_limit
    {R δ:ℝ→ℝ} {b γ h:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (gp:0≤γ) (Rc:ContinuousAt R b) (Rb:R b=1)
    (D:Tendsto δ (𝓝 b) (𝓝 0))
    (E:∀ᶠ s in 𝓝 b,ActualQuarticWeightedEnvelope R γ h m χ φ mom s (δ s))
    (Ends:∀ᶠ s in 𝓝 b,OriginalIndividualTipFluxEnd (R s) γ h s m χ φ):
    Tendsto (originalMovingMetricProfile R m χ) (𝓝 b ×ˢ 𝓝[>](0:ℝ)) (𝓝 (![0,2,0,1/2]:Fin 4→ℝ)):=by
  let L:=𝓝 b ×ˢ 𝓝[>](0:ℝ)
  have C:=original_quartic_joint_tip_speed_coefficients gp Rc Rb D E Ends
  have T:Tendsto (Prod.snd:ℝ×ℝ→ℝ) L (𝓝 0):=tendsto_snd.mono_right nhdsWithin_le_nhds
  have tp:∀ᶠ w:ℝ×ℝ in L,0<w.2:=tendsto_snd.eventually (self_mem_nhdsWithin:Ioi (0:ℝ)∈𝓝[>](0:ℝ))
  have S:Tendsto ((fun w:ℝ×ℝ=>movingOriginalSpeed R m χ w.1 w.2)) L (𝓝 0):=by
    have H:=C.speedRatio.mul T
    rw [mul_zero] at H
    apply H.congr'
    filter_upwards [tp] with w hw
    exact div_mul_cancel₀ _ hw.ne'
  have V:Tendsto (fun w:ℝ×ℝ=>w.2/movingOriginalSpeed R m χ w.1 w.2) L (𝓝 (1/2)):=by
    simpa [inv_div,one_div] using C.speedRatio.inv₀ (by norm_num:(2:ℝ)≠0)
  apply tendsto_pi_nhds.mpr
  intro i;fin_cases i
  · exact S
  · exact C.speedPrime
  · exact C.density
  · exact V

theorem original_moving_matter_tip_profile_limit
    {R δ:ℝ→ℝ} {b γ h:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (gp:0≤γ) (Rc:ContinuousAt R b) (Rb:R b=1)
    (D:Tendsto δ (𝓝 b) (𝓝 0))
    (E:∀ᶠ s in 𝓝 b,ActualQuarticWeightedEnvelope R γ h m χ φ mom s (δ s))
    (Ends:∀ᶠ s in 𝓝 b,OriginalIndividualTipFluxEnd (R s) γ h s m χ φ):
    Tendsto (originalMovingMatterProfile R χ φ h) (𝓝 b ×ˢ 𝓝[>](0:ℝ)) (𝓝 (![1,0,0,0,-(9/4)]:Fin 5→ℝ)):=by
  let L:=𝓝 b ×ˢ 𝓝[>](0:ℝ)
  let r:=fun w:ℝ×ℝ=>R w.1+w.2
  have C:=original_quartic_joint_tip_speed_coefficients gp Rc Rb D E Ends
  have RT:Tendsto r L (𝓝 1):=by
    have Q:=Rc.tendsto.comp (tendsto_fst:Tendsto (Prod.fst:ℝ×ℝ→ℝ) L (𝓝 b))
    rw [Rb] at Q
    simpa only [r,Function.comp_apply,add_zero] using Q.add (tendsto_snd.mono_right nhdsWithin_le_nhds:Tendsto (Prod.snd:ℝ×ℝ→ℝ) L (𝓝 0))
  have G:=original_quartic_moving_tip_coordinate_limit (lam:=1) (μ:=1) gp Rc Rb D E
  have F:Tendsto (fun w:ℝ×ℝ=>r w*qBFQuarticForce h (φ (w.1,r w))) L (𝓝 0):=by
    have J:=(tendsto_pi_nhds.mp G) 4
    change Tendsto (fun w:ℝ×ℝ=>r w*qBFQuarticForce h (φ (w.1,r w))) L (𝓝 ((baldFiniteCoordinates 1) 4)) at J
    simpa [baldFiniteCoordinates] using J
  have Q:Tendsto (fun w:ℝ×ℝ=>qBFQuarticForce h (φ (w.1,r w))) L (𝓝 0):=by
    apply (show Tendsto (fun w=>r w*qBFQuarticForce h (φ (w.1,r w))/r w) L (𝓝 0) by simpa [Pi.div_def] using F.div RT one_ne_zero).congr'
    filter_upwards [RT.eventually (Ioi_mem_nhds zero_lt_one)] with w hw
    field_simp [show r w≠0 from hw.ne']
  apply tendsto_pi_nhds.mpr
  intro i;fin_cases i
  · have J:=(tendsto_pi_nhds.mp G) 0
    change Tendsto (fun w:ℝ×ℝ=>qBFMetricLapse χ w.1 (r w)) L (𝓝 ((baldFiniteCoordinates 1) 0)) at J
    change Tendsto (fun w:ℝ×ℝ=>qBFMetricLapse χ w.1 (r w)) L (𝓝 1)
    simpa [baldFiniteCoordinates] using J
  · exact C.gradient
  · exact C.gradPrime
  · exact Q
  · have J:=(tendsto_pi_nhds.mp G) 6
    change Tendsto (fun w:ℝ×ℝ=>qBFQuarticCurvature h (φ (w.1,r w))) L (𝓝 ((baldFiniteCoordinates 1) 6)) at J
    change Tendsto (fun w:ℝ×ℝ=>qBFQuarticCurvature h (φ (w.1,r w))) L (𝓝 (-(9/4):ℝ))
    simpa [baldFiniteCoordinates] using J

#print axioms original_moving_metric_tip_profile_limit
#print axioms original_moving_matter_tip_profile_limit
end AdS4CFT3.Scalar.Thermal.Homogeneous
