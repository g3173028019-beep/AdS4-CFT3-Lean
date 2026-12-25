import AdS4CFT3.ThermalHairHomogeneousLegacyMovingJointUV
import AdS4CFT3.ThermalHairPolarDynamicFamilyJointAngularPhysicalEnds

/-! The true original joint BF/geometry rates give the physical large-angular UV positivity. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale Polar.Flux.DynamicChart.UVScale.Angular
open scoped Topology

theorem original_quartic_family_joint_UV_positive
    {R δ:ℝ→ℝ} {b γ lam μ h κ a:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (gp:0<γ) (hp:0≤h) (mp:0<μ) (cut:∀r≥a,0<robinEll μ κ r)
    (Rc:ContinuousAt R b)
    (D:Tendsto δ (𝓝 b) (𝓝 0))
    (E:∀ᶠ s in 𝓝 b,ActualQuarticWeightedEnvelope R γ h m χ φ mom s (δ s)):
    let P:=movingLegacyQuartic R γ lam μ h m χ φ
    ∀ᶠ v:(ℝ×ℝ)×ℝ in (𝓝 b ×ˢ atTop) ×ˢ 𝓝[>](0:ℝ),
      AngularPositive (movingAngularPhysicalBackground P v.1) v.2
        (movingAngularTheta P μ κ a v.1) (movingAngularTau P μ κ a v.1):=by
  dsimp only
  let P:=movingLegacyQuartic R γ lam μ h m χ φ
  let x:=movingZeroAngleCoordinates P
  let B:=movingAngularPhysicalBackground P
  have RA:ContinuousAt (fun s=>(P s).R) b:=Rc
  have UV:=original_quartic_moving_UV_from_envelope (lam:=lam) (μ:=μ) gp.le hp Rc D E
  have UVJ:=moving_actual_angular_UV_joint_positive (P:=P) (b:=b) (g:=γ) (μ:=μ) (κ:=κ) (a:=a) (C:=max 3 (3*h)) gp mp cut RA
    (Eventually.of_forall fun _=>rfl) UV.coordinates
    (show (1:ℝ) ≤ max 3 (3*h) from le_trans (by norm_num) (le_max_left _ _))
    UV.transverseF UV.transverseM UV.cubicP UV.cubicPQ
  exact UVJ

#print axioms original_quartic_family_joint_UV_positive

end AdS4CFT3.Scalar.Thermal.Homogeneous
