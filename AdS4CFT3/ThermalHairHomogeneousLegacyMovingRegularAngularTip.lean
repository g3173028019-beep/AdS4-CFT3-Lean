import AdS4CFT3.ThermalHairHomogeneousLegacyMovingAngularForceJoint

/-! # Genuine regular joint angular tip from the physical quartic family

All regular tip coordinates, including the Schur force
quotient h, now follow from the original weighted fields,
individual true regular horizon speed/gradient data, and
the exact common-zero KG flux derivative. The apparent
division by vanishing speed has been removed using the
actual nonlinear KG equation.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale Polar.Flux.DynamicChart.UVScale.Angular
open scoped Topology

def actualBaldAngularTip (γ:ℝ):Tip.TipBackground:=⟨1,0,2,0,0,1,γ,-(9/4)⟩

theorem original_quartic_moving_regular_angular_tip
    {R δ:ℝ→ℝ} {b γ lam μ h:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (gp:0≤γ) (Rc:ContinuousAt R b) (Rb:R b=1)
    (D:Tendsto δ (𝓝 b) (𝓝 0))
    (E:∀ᶠ s in 𝓝 b,ActualQuarticWeightedEnvelope R γ h m χ φ mom s (δ s))
    (Ends:∀ᶠ s in 𝓝 b,OriginalIndividualTipFluxEnd (R s) γ h s m χ φ):
    Tip.JointTip (𝓝 b ×ˢ 𝓝[>](0:ℝ))
      (fun w=>Tip.fromBackground (movingAngularPhysicalBackground (movingLegacyQuartic R γ lam μ h m χ φ) w))
      (actualBaldAngularTip γ) (fun _=>0):=by
  let A:=movingLegacyQuartic R γ lam μ h m χ φ
  let L:Filter (ℝ×ℝ):=𝓝 b ×ˢ 𝓝[>](0:ℝ)
  let r:=movingPhysicalRadius A
  let x:=movingZeroAngleCoordinates A
  let B:=fun w=>Tip.fromBackground (movingAngularPhysicalBackground A w)
  have T:=moving_physical_radius_joint_tip (P:=A) Rc
  change Tendsto r L (𝓝 (R b)) at T
  rw [Rb] at T
  have H:=original_quartic_moving_tip_coordinate_limit (lam:=lam) (μ:=μ) gp Rc Rb D E
  have J:=tendsto_pi_nhds.mp H
  have d0:Tendsto (fun w=>(B w).d) L (𝓝 (1:ℝ)):=J 0
  have F0:Tendsto (fun w=>(B w).F) L (𝓝 (0:ℝ)):=by
    change Tendsto (fun w=>x w 1) L (𝓝 0)
    simpa [x,baldFiniteCoordinates] using J 1
  have e0:Tendsto (fun w=>(B w).e) L (𝓝 (2:ℝ)):=by
    apply (show Tendsto (fun w=>x w 2) L (𝓝 2) from J 2).congr'
    exact Eventually.of_forall fun w=>by
      dsimp [B,x,movingZeroAngleCoordinates,movingAngularPhysicalBackground,Tip.fromBackground,
        physicalBackground,physicalCoordinates,physicalPath,physicalData,toCoordinates,ellR]
      ring
  have p0:Tendsto (fun w=>(B w).P) L (𝓝 (0:ℝ)):=J 3
  have hl:=original_quartic_moving_angular_force_joint_zero (lam:=lam) (μ:=μ) gp Rc Rb D E Ends
  have rho:Tendsto (fun w=>(B w).rho) L (𝓝 (1:ℝ)):=by
    change Tendsto (fun w=>x w 5) L (𝓝 1)
    simpa [x,baldFiniteCoordinates] using J 5
  have mass:Tendsto (fun w=>(B w).mass) L (𝓝 (-(9/4):ℝ)):=J 6
  exact ⟨d0,F0,e0,p0,hl,rho,tendsto_const_nhds,mass,tendsto_const_nhds⟩

#print axioms original_quartic_moving_regular_angular_tip
end AdS4CFT3.Scalar.Thermal.Homogeneous

