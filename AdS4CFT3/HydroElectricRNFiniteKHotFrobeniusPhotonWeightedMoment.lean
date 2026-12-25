import AdS4CFT3.HydroElectricRNNormalizationWeightedMoment
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPhotonChart
/-!
# Actual unit-source photon joint moment and exact Wronskian jet
The common chart produces true normalized photon fields on
both sides of the frequency axis. Weighted moment continuity
survives division by the nonzero actual UV source. At the
threshold the actual field is X=1−γu; the existing exact
all-frequency photon Wronskian therefore yields the
momentum-corrected physical optical jet without a causal
restriction.
-/
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotShearHydro HotPhotonHydro HomogeneousStatic HomogeneousOptical HotDarboux

theorem photon_joint_weighted_moment_limit {a:ℝ} (ha:0≤a) (hot:a<3) {w:ℝ→ℂ}
    (W:ContinuousOn w (Icc 0 1)) {M:ℝ} (Mw:∀u∈Icc (0:ℝ) 1,‖w u‖≤M):
    Tendsto (fun p=>∫u in (0:ℝ)..1,w u*photonJointY a ha hot p u) (𝓝 photonBase)
      (𝓝 (∫u in (0:ℝ)..1,w u*staticX a u)):=by
  let A:=photonChart a ha hot
  have UC:ContinuousAt (photonJointU a ha hot) photonBase:=A.source_continuousAt
  have M0:Tendsto (fun p:FrobParameter=>∫u in (0:ℝ)..1,w u*A.Y p u) (𝓝 photonBase)
      (𝓝 (∫u in (0:ℝ)..1,w u*A.Y photonBase u)):=A.weighted_moment_continuousAt W Mw
  have E:EqOn (fun u=>(photonJointU a ha hot photonBase)⁻¹*A.Y photonBase u)
      (staticX a) (Icc 0 1):=photon_joint_base_field ha hot
  change Tendsto (fun p:FrobParameter=>∫u in (0:ℝ)..1,w u*((photonJointU a ha hot p)⁻¹*A.Y p u))
      (𝓝 photonBase) (𝓝 (∫u in (0:ℝ)..1,w u*staticX a u))
  exact normalized_weighted_integral_tendsto (F:=A.Y) (U:=photonJointU a ha hot)
    (z:=photonJointU a ha hot photonBase) (y:=A.Y photonBase) (w:=w)
    (photon_base_source_nonzero ha hot) UC.tendsto M0 (staticX a) E

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
