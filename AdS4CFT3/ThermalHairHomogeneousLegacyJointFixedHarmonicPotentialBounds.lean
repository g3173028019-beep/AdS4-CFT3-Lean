import AdS4CFT3.ThermalHairHomogeneousLegacyActualHighAngularFamilyStability
import AdS4CFT3.ThermalHairPolarDynamicMovingFixedHarmonicJointBounds

/-! # Original near-bald quartic actual uniform fixed-angle Robin bounds

For each fixed positive harmonic the same true
original nonlinear on-shell weighted branch provides
the joint actual compact tip, BF UV transverse
curvature and cubic rates, and actual finite-radius
coordinate continuity. With its individual complete
physical background these are precisely the conditions
needed for the full coupled normalized Robin matrix
and Gram comparison. No scalar-only estimate or
independent joint potential bound is imposed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale Polar.Flux.DynamicChart.UVScale.Angular
open scoped Topology

set_option maxHeartbeats 400000 in
theorem original_quartic_moving_fixed_harmonic_joint_bounds
    {R δ:ℝ→ℝ} {b γ lam μ h κ a:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (gp:0<γ) (hp:0≤h) (lp:0<lam) (mp:0<μ) (ap:1<a)
    (cut:∀r≥a,0<robinEll μ κ r)
    (Rc:ContinuousAt R b) (Rb:R b=1)
    (D:Tendsto δ (𝓝 b) (𝓝 0))
    (E:∀ᶠ s in 𝓝 b,ActualQuarticWeightedEnvelope R γ h m χ φ mom s (δ s))
    (onShell:∀s,QBFArealEquilibria (R s) γ s (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h) m χ φ mom)
    (physical:∀s,LegacyQuarticPhysicalEnds (R s) γ lam μ s h m χ φ):
    MovingRobinJointBounds b (movingLegacyQuartic R γ lam μ h m χ φ) lam μ κ a:=by
  let P:=movingLegacyQuartic R γ lam μ h m χ φ
  have E0:∀ᶠ s in 𝓝 b,OriginalIndividualTipFluxEnd (R s) γ h s m χ φ:=
    Eventually.of_forall fun s=>original_individual_tip_flux_end_from_physical (physical s)
  have B(s:ℝ):WeylBackground ((P s).withHarmonic lam):=
    (physical s).actual_original_legacy_WeylBackground (onShell s)
  have Tip:Tendsto (movingZeroAngleCoordinates P) (𝓝 b ×ˢ 𝓝[>](0:ℝ)) (𝓝 (baldFixedAngularTip 0)):=by
    have e:baldFiniteCoordinates 1=baldFixedAngularTip 0:=by
      funext i;fin_cases i <;> norm_num [baldFiniteCoordinates,baldFixedAngularTip]
    rw [←e]
    exact original_quartic_moving_tip_coordinate_limit gp.le Rc Rb D E
  have UV:=original_quartic_moving_UV_from_envelope (lam:=lam) (μ:=μ) gp.le hp Rc D E
  have C0:∀t>0,ContinuousAt (movingZeroAngleCoordinates P) (b,t):=
    original_quartic_annular_joint_continuity (lam:=lam) (μ:=μ) gp.le Rc Rb D E
  obtain ⟨_,Th,Ta,_,_,_,_⟩:=original_quartic_family_joint_angular_annulus (lam:=lam) (μ:=μ) (κ:=κ) (a:=a) gp hp mp ap cut Rc Rb D E E0
  have Rp:0<(P b).R:=by change 0<R b;rw [Rb];norm_num
  have Ra:(P b).R<a:=by change R b<a;rw [Rb];exact ap
  have C1:(1:ℝ) ≤ max 3 (3*h):=(show (1:ℝ)≤3 by norm_num).trans (le_max_left _ _)
  exact moving_fixed_harmonic_actual_joint_bounds gp lp mp (fun _=>rfl) Rc Rp Ra cut B Tip UV.coordinates C1
    UV.transverseF UV.transverseM UV.cubicP UV.cubicPQ C0 Th Ta

#print axioms original_quartic_moving_fixed_harmonic_joint_bounds
end AdS4CFT3.Scalar.Thermal.Homogeneous
