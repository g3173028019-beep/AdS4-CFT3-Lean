import AdS4CFT3.ThermalHairHomogeneousLegacyMovingRegularAngularTip
import AdS4CFT3.ThermalHairPolarDynamicFamilyJointAngularPhysicalEnds

/-! The true original joint regular tip gives the physical large-angular tip positivity. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale Polar.Flux.DynamicChart.UVScale.Angular
open scoped Topology

theorem original_quartic_family_joint_tip_positive
    {R δ:ℝ→ℝ} {b γ lam μ h κ a:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (gp:0<γ) (ap:1<a)
    (Rc:ContinuousAt R b) (Rb:R b=1)
    (D:Tendsto δ (𝓝 b) (𝓝 0))
    (E:∀ᶠ s in 𝓝 b,ActualQuarticWeightedEnvelope R γ h m χ φ mom s (δ s))
    (Ends:∀ᶠ s in 𝓝 b,OriginalIndividualTipFluxEnd (R s) γ h s m χ φ):
    let P:=movingLegacyQuartic R γ lam μ h m χ φ
    ∀ᶠ v:(ℝ×ℝ)×ℝ in (𝓝 b ×ˢ 𝓝[>](0:ℝ)) ×ˢ 𝓝[>](0:ℝ),
      AngularPositive (movingAngularPhysicalBackground P v.1) v.2
        (movingAngularTheta P μ κ a v.1) (movingAngularTau P μ κ a v.1):=by
  dsimp only
  let P:=movingLegacyQuartic R γ lam μ h m χ φ
  let x:=movingZeroAngleCoordinates P
  let B:=movingAngularPhysicalBackground P
  have RA:ContinuousAt (fun s=>(P s).R) b:=Rc
  have rb:(P b).R=1:=Rb
  have Rtip:(P b).R<a:=by rw [rb];exact ap
  have RT:=original_quartic_moving_regular_angular_tip (lam:=lam) (μ:=μ) gp.le Rc Rb D E Ends
  let l:Filter (ℝ×ℝ):=𝓝 b ×ˢ 𝓝[>](0:ℝ)
  have fr:Tendsto (Prod.fst:ℝ×ℝ→ℝ) l (𝓝 b):=tendsto_fst
  have tpos:∀ᶠ w:ℝ×ℝ in l,0<w.2:=tendsto_snd.eventually (self_mem_nhdsWithin:Ioi (0:ℝ)∈𝓝[>](0:ℝ))
  have dp:∀ᶠ w in l,0<(B w).d:=Eventually.of_forall fun _=>Real.exp_pos _
  have sp:∀ᶠ w in l,0<(B w).F:=by
    filter_upwards [fr.eventually E,fr.eventually Ends,tpos] with w E End ht
    have hr:R w.1<R w.1+w.2:=by linarith
    change 0<legacyArealSpeed (qBFMetricLapse χ w.1) (qBFMetricBlack m w.1) (R w.1+w.2)/(R w.1+w.2)^2
    exact div_pos (End.speedPositive _ hr) (sq_pos_of_pos (E.onShell.radius.trans hr))
  have I:=moving_actual_angular_tip_joint_positive (P:=P) (b:=b) (μ:=μ) (κ:=κ) (a:=a) RA Rtip RT
    (by norm_num [actualBaldAngularTip]:(0:ℝ)<(actualBaldAngularTip γ).d) gp (by norm_num [actualBaldAngularTip]:(0:ℝ)<(actualBaldAngularTip γ).rho) dp sp
  exact I

#print axioms original_quartic_family_joint_tip_positive

end AdS4CFT3.Scalar.Thermal.Homogeneous
