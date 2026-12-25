import AdS4CFT3.ThermalHairHomogeneousLegacyMovingSeedAdvancedPacket
import AdS4CFT3.ThermalHairPolarJointActualNormalizedSourceCharacteristic
import AdS4CFT3.ThermalHairPolarDynamicReducedTipAdapter
import AdS4CFT3.ThermalHairPolarDynamicOpticalPhase
import AdS4CFT3.ThermalHairPolarNonextremalClockDivergence

/-! # Original two normalized moving source columns capture every physical growing Robin mode

The true original advanced size and matter horizon
normalizations give the two actual physical incoming
packets. Derive their genuinely decaying optical phase
from the nonextremal physical horizon lapse/speed
and its actual boundary-normalized optical primitive.
The archived canonical incoming-plane spanning and
constraint uniqueness theorem identifies the zero
set of the actual physical joint source determinant
with all true coupled growing modes of this original
background, at each Re z>0. No independently chosen
analytic incoming selection or mode-completeness
hypothesis is added.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Frequency Polar.FiniteTransfer Polar.Flux Polar.Flux.Window
open Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale Polar.Flux.DynamicChart.StaticFrequency
open scoped Topology

set_option maxHeartbeats 500000 in
theorem actual_original_moving_seed_pair_characteristic
    {R k d₀ p₀ p₁ l B₀ U₀:ℝ→ℝ} {γ lam μ h a t e:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (T:OriginalHorizonLimits R k d₀ p₀ p₁ l B₀ U₀ m χ φ h t)
    (K:OriginalMetricSlab R k m χ a t)
    (A:QBFArealEquilibria (R t) γ t (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h) m χ φ mom)
    (Fpos:∀r>R t,0<qBFMetricBlack m t r)
    (τ:ℝ→ℝ) (clock:∀r>R t,HasDerivAt τ (1/legacyArealSpeed (qBFMetricLapse χ t) (qBFMetricBlack m t) r) r)
    (gp:0≤γ) (lp:0<lam) (mp:0<μ) {z:ℂ} (zp:0<z.re)
    {U V:Seed (R t) (R t+a)}
    (H:OriginalMovingRealExterior R γ lam μ h e m χ φ t)
    (F:let P:=legacyQuarticProblem (R t) γ lam μ t h m χ φ
      GeometricRates P.d P.s P.Z (qBFFamilySlice φ t) P.p)
    (BG:WeylBackground (legacyQuarticProblem (R t) γ lam μ t h m χ φ))
    (ep:0<e) (ea:e<a) (κ:ℝ)
    (SU:SeedODE K.interval (canonicalSlab T K)
      (qBFMetricLapse χ t) (legacyArealSpeed (qBFMetricLapse χ t) (qBFMetricBlack m t)) (k t) γ lam z 1 0 U)
    (SV:SeedODE K.interval (canonicalSlab T K)
      (qBFMetricLapse χ t) (legacyArealSpeed (qBFMetricLapse χ t) (qBFMetricBlack m t)) (k t) γ lam z 0 1 V):
    let P:=legacyQuarticProblem (R t) γ lam μ t h m χ φ
    let h0:=fun r:ℝ=>Complex.exp (z*(τ r:ℂ))
    let u:=stationary (R t+e:ℝ) (P.s (R t+e)) z (h0 (R t+e))
      (advancedAt U ⟨R t+e,⟨by linarith,by linarith⟩⟩)
    let v:=stationary (R t+e:ℝ) (P.s (R t+e)) z (h0 (R t+e))
      (advancedAt V ⟨R t+e,⟨by linarith,by linarith⟩⟩)
    let S:=JointActualBoundaryColumn.ofWave (fun (_:Unit) r=>physicalState r (H.chart.solution γ lam z u r))
    let Z:=JointActualBoundaryColumn.ofWave (fun (_:Unit) r=>physicalState r (H.chart.solution γ lam z v r))
    RealRobinMode P κ z↔S.robinDeterminant Z (fun _=>κ) (fun _=>μ) ()=0:=by
  let P:=legacyQuarticProblem (R t) γ lam μ t h m χ φ
  let h0:=fun r:ℝ=>Complex.exp (z*(τ r:ℂ))
  have zn:z≠0:=by intro q;rw [q,Complex.zero_re] at zp;exact lt_irrefl _ zp
  obtain ⟨sl,zl⟩:=actual_horizon_real_speed_redshift_limits T BG.geom
  let tip:=ReducedPhysicalTip.fromNonextremalRealLimits BG T.lapseTipPos T.gravity T.lapseTip sl zl T.scalarTip T.potentialTip
  have clock0:=true_nonextremal_optical_clock_atBot T.gravity T.speed T.speedRatio clock
  have decay:Tendsto h0 (𝓝[>](R t)) (𝓝 0):=actual_optical_factor_zero clock0 zp
  have nonzero:∀ᶠ r:ℝ in 𝓝[>](R t),h0 r≠0:=Eventually.of_forall fun _=>Complex.exp_ne_zero _
  obtain ⟨W,cu,vu⟩:=actual_original_moving_seed_advanced_packet T K A Fpos τ clock gp lp mp zp.le zn H F ep ea SU
  obtain ⟨V0,cv,vv⟩:=actual_original_moving_seed_advanced_packet T K A Fpos τ clock gp lp mp zp.le zn H F ep ea SV
  exact joint_normalized_actual_source_robin_characteristic BG tip zn _ _ () κ h0 nonzero decay W V0 cu vu cv vv

#print axioms actual_original_moving_seed_pair_characteristic
end AdS4CFT3.Scalar.Thermal.Homogeneous
