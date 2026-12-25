import AdS4CFT3.ThermalHairHomogeneousBackgroundBFSqrtReal
import AdS4CFT3.ThermalHairHomogeneousPhysicalFluxEndpoints

/-! # Identify original real BF value and normal with the actual homogeneous optical readout

At positive areal radius r√r=r^(3/2). The original real
scaled field and derivative have exactly the actual physical
BF optical readout, using ψ=rφ and η=S(φ+r p), where p is the
same true background scalar gradient. Equality is local on the
physical exterior, not a statement of a linearized background mode.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open scoped Topology

theorem actual_background_BF_optical_readouts {r:ℝ} (rp:0<r) {s:ℝ→ℝ} (sn:s r≠0)
    (φ p:ℝ→ℝ):
    homogeneousBFValue (masterField (realLift φ)) r=(backgroundBFValue φ r:ℂ)∧
    homogeneousBFNormal s (masterField (realLift φ))
      (masterOpticalNormal (realLift s) (realLift φ) (realLift p)) r=(backgroundBFNormal φ p r:ℂ):=by
  obtain ⟨X,N⟩:=actual_homogeneous_BF_readout rp sn (realLift φ) (realLift p)
  rw [X,N]
  unfold backgroundBFValue backgroundBFNormal backgroundBFWeight dynBFWeight realLift
  push_cast
  constructor <;> ring

#print axioms actual_background_BF_optical_readouts
end AdS4CFT3.Scalar.Thermal.Homogeneous
