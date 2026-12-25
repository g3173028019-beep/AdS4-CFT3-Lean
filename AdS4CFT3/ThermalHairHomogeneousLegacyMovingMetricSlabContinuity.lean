import AdS4CFT3.ThermalHairHomogeneousLegacyMovingMetricSlabComponent
import AdS4CFT3.ThermalHairHomogeneousLegacyMovingPhysicalCoefficientProfiles
import AdS4CFT3.ThermalHairPolarMovingSlabClosedProfileContinuity
import AdS4CFT3.ThermalHairPolarMovingHorizonReductionContinuity

/-! Actual physical metric slab paths and derived gravity continuity. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real
open Polar.Frequency
open scoped Topology

theorem actual_original_moving_metric_slab_continuity
    {R k δ:ℝ→ℝ} {b γ h a:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (ap:0<a) (gp:0≤γ) (Rc:ContinuousAt R b) (Rb:R b=1)
    (D:Tendsto δ (𝓝 b) (𝓝 0))
    (E:∀ᶠ s in 𝓝 b,ActualQuarticWeightedEnvelope R γ h m χ φ mom s (δ s))
    (Ends:∀ᶠ s in 𝓝 b,OriginalIndividualTipFluxEnd (R s) γ h s m χ φ)
    (G:∀s,OriginalMetricSlab R k m χ a s)
    (pos:∀s,∀r>R s,0<legacyArealSpeed (qBFMetricLapse χ s) (qBFMetricBlack m s) r):
    MovingMetricPathContinuity R k (qBFMetricLapse χ)
      (fun s=>legacyArealSpeed (qBFMetricLapse χ s) (qBFMetricBlack m s)) G b:=by
  have q:=original_moving_metric_tip_profile_limit gp Rc Rb D E Ends
  have int:=original_moving_metric_positive_distance_continuity gp Rc Rb D E Ends
  have W(i:Fin 4):ContinuousAt (fun s=>movingSlabPullback (R s) a (movingMetricSlabComponent (G s) i)) b:=by
    apply movingSlab_closed_profile_joint_norm ap R (fun s=>movingMetricSlabComponent (G s) i) (c:=((![0,2,0,1/2]:Fin 4→ℝ) i:ℂ))
      (fun w=>(originalMovingMetricProfile R m χ w i:ℂ)) (fun s t tp=>movingMetricSlabComponent_exterior (G s) (pos s) i t tp)
    · exact (Complex.continuous_ofReal.tendsto _).comp ((tendsto_pi_nhds.mp q) i)
    · intro t ht
      have C0:ContinuousAt (fun w:ℝ×ℝ=>originalMovingMetricProfile R m χ w i) (b,t):=(continuous_apply i).continuousAt.comp (int t ht.1).1
      exact Complex.continuous_ofReal.continuousAt.comp C0
  have prime:ContinuousAt (fun s=>movingSlabPullback (R s) a (G s).speedPrime) b:=W 1
  have K:ContinuousAt (fun s=>k s) b:=by
    let t:Icc (0:ℝ) a:=⟨0,⟨le_rfl,ap.le⟩⟩
    have C:ContinuousAt (fun s=>(movingSlabPullback (R s) a (G s).speedPrime t).re) b:=
      Complex.continuous_re.continuousAt.comp ((continuous_eval_const t).continuousAt.comp prime)
    have H(s:ℝ):(movingSlabPullback (R s) a (G s).speedPrime t).re=k s:=by
      change ((G s).speedPrime ((movingSlabHomeomorph (R s) a) t)).re=k s
      have e:(movingSlabHomeomorph (R s) a) t=⟨R s,⟨le_rfl,(G s).interval.le⟩⟩:=by
        apply Subtype.ext;change R s+0=R s;ring
      rw [e,(G s).primeTip,Complex.ofReal_re]
    simpa only [H] using C
  exact ⟨Rc,K,W 0,prime,W 2,W 3⟩

#print axioms actual_original_moving_metric_slab_continuity
end AdS4CFT3.Scalar.Thermal.Homogeneous
