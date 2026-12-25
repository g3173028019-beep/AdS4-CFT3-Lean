import AdS4CFT3.ThermalHairHomogeneousCooperativeZeroTip
import AdS4CFT3.ThermalHairHomogeneousStaticRatioRows

/-! Genuine static nodeless master comparison across the entire physical exterior. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem actual_static_nodeless_master_positive_pair
    {R n:ℝ} (np:0<n) {s U:ℝ→ℝ} {ψ₀ η₀ ψ η:ℝ→ℂ}
    (S:RealOpticalMasterRows R 0 s U ψ₀ η₀) (H:RealOpticalMasterRows R (n:ℂ) s U ψ η)
    (sp:∀r>R,0<s r) (pos:∀r>R,0<(ψ₀ r).re)
    (tip0:∀ᶠ r in 𝓝[>]R,0<(ψ r).re)
    (wt:Tendsto (realStaticCrossWronskian ψ₀ η₀ ψ η) (𝓝[>]R) (𝓝 0)):
    (∀r>R,0<(ψ r).re∧0<realStaticCrossWronskian ψ₀ η₀ ψ η r)∧
      StrictMonoOn (realStaticCrossWronskian ψ₀ η₀ ψ η) (Ioi R):=by
  let w:=realStaticCrossWronskian ψ₀ η₀ ψ η
  let x:=fun r=>(ψ r).re/(ψ₀ r).re
  have tip:∀ᶠ r in 𝓝[>]R,0<x r:=by
    filter_upwards [self_mem_nhdsWithin,tip0] with r hr p
    exact div_pos p (pos r hr)
  have E:=actual_static_ratio_cross_Wronskian_rows S H sp pos
  obtain ⟨pw,mono⟩:=positive_cooperative_zero_normal_tip E.1 E.2
    (fun r hr=>one_div_pos.mpr (mul_pos (sp r hr) (sq_pos_of_pos (pos r hr))))
    (fun r hr=>div_pos (mul_pos (sq_pos_of_pos np) (sq_pos_of_pos (pos r hr))) (sp r hr)) tip wt
  refine ⟨fun r hr=>⟨?_,(pw r hr).2⟩,mono⟩
  exact (div_pos_iff_of_pos_right (pos r hr)).mp (pw r hr).1

#print axioms actual_static_nodeless_master_positive_pair
end AdS4CFT3.Scalar.Thermal.Homogeneous
