import AdS4CFT3.ThermalHairHomogeneousLegacyMovingFiniteGeometry
import AdS4CFT3.ThermalHairHomogeneousLegacyMovingTipGradientDerivative
import AdS4CFT3.ThermalHairPolarDynamicFamilyJointAngularPhysicalEnds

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

theorem original_quartic_family_joint_angular_annulus
    {R δ:ℝ→ℝ} {b γ lam μ h κ a:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (gp:0<γ) (hp:0≤h) (mp:0<μ) (ap:1<a) (cut:∀r≥a,0<robinEll μ κ r)
    (Rc:ContinuousAt R b) (Rb:R b=1)
    (D:Tendsto δ (𝓝 b) (𝓝 0))
    (E:∀ᶠ s in 𝓝 b,ActualQuarticWeightedEnvelope R γ h m χ φ mom s (δ s))
    (Ends:∀ᶠ s in 𝓝 b,OriginalIndividualTipFluxEnd (R s) γ h s m χ φ):
    let P:=movingLegacyQuartic R γ lam μ h m χ φ
    let B:=movingAngularPhysicalBackground P
    (∀t>0,ContinuousAtBackground B (b,t))∧
    (∀t>0,ContinuousAt (movingAngularTheta P μ κ a) (b,t))∧
    (∀t>0,ContinuousAt (movingAngularTau P μ κ a) (b,t))∧
    (∀t>0,0<(B (b,t)).d)∧(∀t>0,0<(B (b,t)).F)∧(∀t>0,0<(B (b,t)).g)∧(∀t>0,0<(B (b,t)).rho):=by
  dsimp only
  let P:=movingLegacyQuartic R γ lam μ h m χ φ
  let x:=movingZeroAngleCoordinates P
  let B:=movingAngularPhysicalBackground P
  have xc:=original_quartic_annular_joint_continuity (lam:=lam) (μ:=μ) gp.le Rc Rb D E
  have Eq:∀w,B w=fromFixedCoordinates γ 0 (x w):=by
    intro w
    let A:=P w.1
    exact (physical_background_from_fixed A.d A.s A.Z A.p A.b A.M A.g 0 (movingPhysicalRadius P w)).symm
  have C:∀t>0,ContinuousAtBackground B (b,t):=by
    intro t ht
    have H:ContinuousAt x (b,t):=xc t ht
    constructor
    · simp only [Eq,fromFixedCoordinates];exact (continuous_apply (0:Fin 7)).continuousAt.comp H
    · simp only [Eq,fromFixedCoordinates];exact (continuous_apply (1:Fin 7)).continuousAt.comp H
    · simp only [Eq,fromFixedCoordinates,zero_mul,sub_zero];exact (continuous_apply (2:Fin 7)).continuousAt.comp H
    · simp only [Eq,fromFixedCoordinates];exact (continuous_apply (3:Fin 7)).continuousAt.comp H
    · simp only [Eq,fromFixedCoordinates];exact (continuous_apply (4:Fin 7)).continuousAt.comp H
    · simp only [Eq,fromFixedCoordinates];exact (continuous_apply (5:Fin 7)).continuousAt.comp H
    · simp only [Eq,fromFixedCoordinates];exact continuousAt_const
    · simp only [Eq,fromFixedCoordinates];exact (continuous_apply (6:Fin 7)).continuousAt.comp H
  have RC(t:ℝ):ContinuousAt (movingPhysicalRadius P) (b,t):=by
    change ContinuousAt (fun w:ℝ×ℝ=>R w.1+w.2) (b,t)
    exact (Rc.comp continuous_fst.continuousAt).add continuous_snd.continuousAt
  have TC:∀t>0,ContinuousAt (movingAngularTheta P μ κ a) (b,t):=by
    intro t ht
    have r1:(1:ℝ) < movingPhysicalRadius P (b,t):=by
      change 1<R b+t
      rw [Rb]
      linarith
    exact (robinTheta_C1_exterior (by norm_num:0<(1:ℝ)) mp cut _ r1).continuousAt.comp (RC t)
  have DC:∀t>0,ContinuousAt (movingAngularTau P μ κ a) (b,t):=by
    intro t ht
    have r1:(1:ℝ) < movingPhysicalRadius P (b,t):=by
      change 1<R b+t
      rw [Rb]
      linarith
    have Q:=robinTau_continuous_exterior (by norm_num:0<(1:ℝ)) mp cut
    exact ContinuousAt.comp (f:=movingPhysicalRadius P) (x:=(b,t)) ((Q _ r1).continuousAt (Ioi_mem_nhds r1)) (RC t)
  have d:∀t>0,0<(B (b,t)).d:=fun _ _=>Real.exp_pos _
  have f:∀t>0,0<(B (b,t)).F:=by
    intro t ht
    have hr:R b<R b+t:=by linarith
    change 0<legacyArealSpeed (qBFMetricLapse χ b) (qBFMetricBlack m b) (R b+t)/(R b+t)^2
    exact div_pos (Ends.self_of_nhds.speedPositive _ hr) (sq_pos_of_pos (E.self_of_nhds.onShell.radius.trans hr))
  have g:∀t>0,0<(B (b,t)).g:=fun _ _=>gp
  have rho:∀t>0,0<(B (b,t)).rho:=by
    intro t ht
    change 0<((R b+t)⁻¹)^2
    rw [Rb]
    positivity
  exact ⟨C,TC,DC,d,f,g,rho⟩

#print axioms original_quartic_family_joint_angular_annulus
end AdS4CFT3.Scalar.Thermal.Homogeneous
