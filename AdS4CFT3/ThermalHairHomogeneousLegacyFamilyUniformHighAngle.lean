import AdS4CFT3.ThermalHairHomogeneousLegacyFamilyAngularEnds
import AdS4CFT3.ThermalHairHomogeneousLegacyFamilyAngularAnnulus
import AdS4CFT3.ThermalHairPolarDynamicFamilyActualHighAngularCap

/-! # One true high-angular cutoff on the original near-bald quartic family

Joint actual tip and UV rates, and ordinary finite-distance
joint continuity all follow from the original on-shell
quartic weighted envelope and individual regular tip data.
Combine the two true physical end estimates and the compact
annular positivity theorem. This supplies a single angular
threshold along the genuine family, not a different cutoff
for every background and not an assumption of joint
high-angle matrix positivity.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale Polar.Flux.DynamicChart.UVScale.Angular
open scoped Topology

theorem original_quartic_family_uniform_high_angle
    {R δ:ℝ→ℝ} {b γ lam μ h κ a:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (gp:0<γ) (hp:0≤h) (mp:0<μ) (ap:1<a) (cut:∀r≥a,0<robinEll μ κ r)
    (Rc:ContinuousAt R b) (Rb:R b=1)
    (D:Tendsto δ (𝓝 b) (𝓝 0))
    (E:∀ᶠ s in 𝓝 b,ActualQuarticWeightedEnvelope R γ h m χ φ mom s (δ s))
    (Ends:∀ᶠ s in 𝓝 b,OriginalIndividualTipFluxEnd (R s) γ h s m χ φ):
    let P:=movingLegacyQuartic R γ lam μ h m χ φ
    ∃L:ℝ,0<L∧∀ᶠ s in 𝓝 b,∀t>0,∀l>L,
      AngularPositive (movingAngularPhysicalBackground P (s,t)) l⁻¹
        (movingAngularTheta P μ κ a (s,t)) (movingAngularTau P μ κ a (s,t)):=by
  have I:=original_quartic_family_joint_tip_positive (lam:=lam) (μ:=μ) (κ:=κ) (a:=a) gp ap Rc Rb D E Ends
  have U:=original_quartic_family_joint_UV_positive (lam:=lam) (μ:=μ) (κ:=κ) (a:=a) gp hp mp cut Rc D E
  obtain ⟨C,TC,DC,d,f,g,rho⟩:=original_quartic_family_joint_angular_annulus (lam:=lam) (μ:=μ) (κ:=κ) (a:=a) gp hp mp ap cut Rc Rb D E Ends
  exact family_high_angle_cutoff_from_physical_end_joints I U C TC DC d f g rho

#print axioms original_quartic_family_uniform_high_angle
end AdS4CFT3.Scalar.Thermal.Homogeneous
