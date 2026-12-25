import AdS4CFT3.ThermalHairHomogeneousLegacyMovingMatterSlabComponent
import AdS4CFT3.ThermalHairHomogeneousLegacyMovingPhysicalCoefficientProfiles
import AdS4CFT3.ThermalHairPolarMovingCanonicalSlab
import AdS4CFT3.ThermalHairPolarMovingSlabClosedProfileContinuity

/-! Exact original matter closed moving profile norm continuity. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real
open Polar.Frequency
open scoped Topology

theorem actual_original_moving_matter_slab_continuity
    {R k d₀ p₀ p₁ l B₀ U₀ δ:ℝ→ℝ} {b γ h a:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (ap:0<a) (gp:0≤γ) (Rc:ContinuousAt R b) (Rb:R b=1)
    (D:Tendsto δ (𝓝 b) (𝓝 0))
    (E:∀ᶠ s in 𝓝 b,ActualQuarticWeightedEnvelope R γ h m χ φ mom s (δ s))
    (Ends:∀ᶠ s in 𝓝 b,OriginalIndividualTipFluxEnd (R s) γ h s m χ φ)
    (H:∀s,OriginalHorizonLimits R k d₀ p₀ p₁ l B₀ U₀ m χ φ h s):
    MovingMatterPathContinuity (a:=a) R
      (fun s=>realClosed (qBFMetricLapse χ s) (H s).lapseTip (H s).lapseCont)
      (fun s=>realClosed (deriv (qBFFamilySlice φ s)) (H s).scalarTip (H s).profileCont)
      (fun s=>realClosed (deriv (deriv (qBFFamilySlice φ s))) (H s).scalarNormal (H s).secondCont)
      (fun s=>realClosed (fun r=>qBFQuarticForce h (φ (s,r))) (H s).potentialTip (H s).slopeCont)
      (fun s=>realClosed (fun r=>qBFQuarticCurvature h (φ (s,r))) (H s).massTip (H s).massCont) b:=by
  have q:=original_moving_matter_tip_profile_limit gp Rc Rb D E Ends
  have int:=original_moving_metric_positive_distance_continuity gp Rc Rb D E Ends
  have W(i:Fin 5):ContinuousAt (fun s=>movingSlabPullback (R s) a (movingMatterSlabComponent (H s) i)) b:=by
    apply movingSlab_closed_profile_joint_norm ap R (fun s=>movingMatterSlabComponent (H s) i) (c:=((![1,0,0,0,-(9/4)]:Fin 5→ℝ) i:ℂ))
      (fun w=>(originalMovingMatterProfile R χ φ h w i:ℂ)) (fun s t tp=>movingMatterSlabComponent_exterior (H s) i t tp)
    · exact (Complex.continuous_ofReal.tendsto _).comp ((tendsto_pi_nhds.mp q) i)
    · intro t ht
      have C0:ContinuousAt (fun w:ℝ×ℝ=>originalMovingMatterProfile R χ φ h w i) (b,t):=(continuous_apply i).continuousAt.comp (int t ht.1).2
      exact Complex.continuous_ofReal.continuousAt.comp C0
  exact ⟨W 0,W 1,W 2,W 3,W 4⟩

#print axioms actual_original_moving_matter_slab_continuity
end AdS4CFT3.Scalar.Thermal.Homogeneous
