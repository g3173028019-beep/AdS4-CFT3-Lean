import AdS4CFT3.ThermalHairHomogeneousBackgroundBFNormalJet

/-! The genuine real square-root BF weight agrees with the original
radial r^(3/2) at positive radius, including the true scalar normal. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open scoped Topology

theorem background_BF_sqrt_value_eq {r:ℝ} (rp:0<r) (φ:ℝ→ℝ):
    backgroundBFValue φ r=scaledValue φ r:=by
  unfold backgroundBFValue backgroundBFWeight scaledValue
  rw [Real.sqrt_eq_rpow,show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add rp,Real.rpow_one]

theorem background_BF_sqrt_normal_eq {r:ℝ} (rp:0<r) (φ p:ℝ→ℝ):
    backgroundBFNormal φ p r=scaledNormal φ p r:=by
  unfold backgroundBFNormal backgroundBFWeight scaledNormal scaledValue
  rw [Real.sqrt_eq_rpow,show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add rp,Real.rpow_one]
  ring

#print axioms background_BF_sqrt_value_eq
#print axioms background_BF_sqrt_normal_eq
end AdS4CFT3.Scalar.Thermal.Homogeneous
