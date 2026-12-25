import AdS4CFT3.ThermalHairHomogeneousLegacyMovingSeedGlobalOnShell
import AdS4CFT3.ThermalHairHomogeneousLegacyPhysicalSourceRestart
import AdS4CFT3.ThermalHairPolarJointPhysicalColumnFullTrace
import AdS4CFT3.ThermalHairPolarDynamicGlobalStaticNormalizedColumn

/-! # Actual joint normalized original growing source column is a physical incoming packet

For the true normalized moving SeedODE and its exact
globally glued wave, establish the archived physical
advanced incoming column with the actual metric
and both strong BF boundary coefficients read by
the joint source column. This is the needed exact
interface to the canonical two-column spanning and
characteristic determinant theorem.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Frequency Polar.FiniteTransfer Polar.Flux Polar.Flux.Window
open Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale Polar.Flux.DynamicChart.StaticFrequency
open scoped Topology

set_option maxHeartbeats 550000 in
theorem actual_original_moving_seed_advanced_packet
    {R k d₀ p₀ p₁ l B₀ U₀:ℝ→ℝ} {γ lam μ h a t e:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (T:OriginalHorizonLimits R k d₀ p₀ p₁ l B₀ U₀ m χ φ h t)
    (K:OriginalMetricSlab R k m χ a t)
    (A:QBFArealEquilibria (R t) γ t (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h) m χ φ mom)
    (Fpos:∀r>R t,0<qBFMetricBlack m t r)
    (τ:ℝ→ℝ) (clock:∀r>R t,HasDerivAt τ (1/legacyArealSpeed (qBFMetricLapse χ t) (qBFMetricBlack m t) r) r)
    (gp:0≤γ) (lp:0<lam) (mp:0<μ) {z C V:ℂ} (zp:0≤z.re) (zn:z≠0)
    {U:Seed (R t) (R t+a)}
    (H:OriginalMovingRealExterior R γ lam μ h e m χ φ t)
    (F:let P:=legacyQuarticProblem (R t) γ lam μ t h m χ φ
      GeometricRates P.d P.s P.Z (qBFFamilySlice φ t) P.p)
    (ep:0<e) (ea:e<a)
    (SeedRows:SeedODE K.interval (canonicalSlab T K)
      (qBFMetricLapse χ t) (legacyArealSpeed (qBFMetricLapse χ t) (qBFMetricBlack m t)) (k t) γ lam z C V U):
    let P:=legacyQuarticProblem (R t) γ lam μ t h m χ φ
    let h:=fun r:ℝ=>Complex.exp (z*(τ r:ℂ))
    let a:=fun r:ℝ=>advancedAt U (projIcc (R t) (R t+a) K.interval.le r)
    let tip:=advancedAt U (horizonPoint K.interval.le)
    let v:=stationary (R t+e:ℝ) (P.s (R t+e)) z (h (R t+e))
      (advancedAt U ⟨R t+e,⟨by linarith,by linarith⟩⟩)
    let w:=fun r:ℝ=>if r≤R t+e then stationary r (P.s r) z (h r) (a r) else H.chart.solution γ lam z v r
    let S:=JointActualBoundaryColumn.ofWave (fun (_:Unit) r=>physicalState r (H.chart.solution γ lam z v r))
    AdvancedPhysicalColumn P z (S.metric ()) (S.slope ()) (S.scaledPart (fun _=>μ) ()) w h a tip∧tip.size=C∧tip.matter=V:=by
  let P:=legacyQuarticProblem (R t) γ lam μ t h m χ φ
  let h0:=fun r:ℝ=>Complex.exp (z*(τ r:ℂ))
  let adv:=fun r:ℝ=>advancedAt U (projIcc (R t) (R t+a) K.interval.le r)
  let tip:=advancedAt U (horizonPoint K.interval.le)
  let r0:=R t+e
  have er:r0∈Ioo (R t) (R t+a):=⟨by dsimp [r0];linarith,by dsimp [r0];linarith⟩
  let v:=stationary r0 (P.s r0) z (h0 r0) (advancedAt U ⟨r0,Ioo_subset_Icc_self er⟩)
  let w:=fun r:ℝ=>if r≤r0 then stationary r (P.s r) z (h0 r) (adv r) else H.chart.solution γ lam z v r
  let y:=fun (_:Unit) r=>physicalState r (H.chart.solution γ lam z v r)
  let S:=JointActualBoundaryColumn.ofWave y
  have Geo:ConstraintGeometry P.R (realLift P.d) (realLift P.s) (realLift P.Z)
      (realLift P.p) (realLift P.b) (realLift P.M) P.g:=
    legacy_actual_Weyl_background_constraint_geometry A Fpos lam μ
  have density:=true_areal_density_of_constraint_geometry T Geo er.1
  have UV:=actual_joint_physical_column_full_trace (γ:=γ) (l:=lam) H density F mp () z v y (fun _=>rfl)
  obtain ⟨⟨hh,jj,MT0⟩,BF0⟩:=UV
  have MT:MetricTrace z (H.chart.solution γ lam z v) (S.metric ()) hh jj:=MT0
  have BF:BFPacket (dynBFLog μ) dynBFWeight (realLift P.s) (H.chart.solution γ lam z v)
      (S.slope ()) (S.scaledPart (fun _=>μ) ()):=BF0
  have W:=actual_original_moving_seed_global_onShell T K A Fpos τ clock gp lp zp zn H ep ea SeedRows
  have on:OnShell P.R (realLift P.d) (realLift P.s) (realLift P.Z) (realLift P.p)
      (realLift P.b) (realLift P.M) P.g P.lam z w:=W.1
  have N:∀ᶠ r:ℝ in 𝓝[>](R t),r∈Ioo (R t) r0:=Ioo_mem_nhdsGT er.1
  have near:∀ᶠ r:ℝ in 𝓝[>](R t),w r=stationary r (P.s r) z (h0 r) (adv r):=
    N.mono fun r rH=>W.2.1 r rH.2.le
  have far:∀ᶠ r:ℝ in atTop,w r=H.chart.solution γ lam z v r:=
    (eventually_gt_atTop r0).mono fun r rr=>W.2.2 r rr
  have mt:MetricTrace z w (S.metric ()) hh jj:=by
    constructor
    · apply MT.angular.congr'
      filter_upwards [far] with r e;rw [e]
    · apply MT.lapse.congr'
      filter_upwards [far] with r e;rw [e]
    · apply MT.shift.congr'
      filter_upwards [far] with r e;rw [e]
    · apply MT.size.congr'
      filter_upwards [far] with r e;rw [e]
    · apply MT.current.congr'
      filter_upwards [far] with r e;rw [e]
  have bf:BFPacket (dynBFLog μ) dynBFWeight (realLift P.s) w (S.slope ()) (S.scaledPart (fun _=>μ) ()):=by
    constructor
    · apply BF.response.congr'
      filter_upwards [far] with r e;rw [e]
    · apply BF.normal.congr'
      filter_upwards [far] with r e;rw [e]
  have tipL:IngoingDataLimits (R t) adv tip:=
    ⟨actual_seed_component_horizon_limit U.area,actual_seed_component_horizon_limit U.scalar,
      actual_seed_component_horizon_limit U.shift,actual_seed_component_horizon_limit U.scalarNormal,
      actual_seed_component_horizon_limit U.metric⟩
  exact ⟨⟨on,near,tipL,⟨hh,jj,mt⟩,bf⟩,SeedRows.areaPrimitive.1,SeedRows.scalarPrimitive.1⟩

#print axioms actual_original_moving_seed_advanced_packet
end AdS4CFT3.Scalar.Thermal.Homogeneous
