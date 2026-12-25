import AdS4CFT3.ThermalHairPolarDynamicActualDrivenHighGrowthBound
import AdS4CFT3.ThermalHairPolarDynamicActualRobinThreshold

/-!
# Genuine finite-hair high-real-growth Weyl limit χ→−∞

The original physical high-growth energy estimate gives
an upper bound by every fixed real Robin parameter.
The actual Dirichlet cutoff makes the normalized
response exist throughout a sufficiently high positive
tail. Choosing κ arbitrarily negative proves the true
Weyl response tends to −∞. In a Dirichlet-free sector
with finite genuine static response this completes the
exact one-growing-mode / no-growing-mode criterion.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology

namespace AnalyticIncomingSource
variable {P:PhysicalWeylProblem} (C:AnalyticIncomingSource P)

theorem actual_finite_hair_response_high_tail_atBot (B:WeylBackground P)
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r 4)) atTop (𝓝 0)):
    Tendsto (fun z:ℝ=>(C.response (z:ℂ)).re) atTop atBot:=by
  apply tendsto_atBot.2
  intro κ
  obtain ⟨G,G0,bound⟩:=actual_driven_high_real_BF_bound B κ bgQ
  obtain ⟨K,K0,cut⟩:=B.dirichlet_real_growth_cutoff
  let a:=max G K+1
  filter_upwards [eventually_gt_atTop a] with z hz
  have gz : G+1<z := by dsimp [a] at hz;linarith [le_max_left G K]
  have kz : K+1<z := by dsimp [a] at hz;linarith [le_max_right G K]
  have zp:0<z:=by linarith
  have z1 : 1 < z := by linarith
  have zz : z < z^2 := by nlinarith [mul_pos zp (sub_pos.mpr z1)]
  have hG : G < z^2 := (by linarith : G < z).trans zz
  have hK : K < z^2 := (by linarith : K < z).trans zz
  have D:C.dirichletDet (z:ℂ)≠0:=(C.dirichlet_free_iff B zp).mp (cut z zp hK)
  exact bound z zp hG (C.response (z:ℂ)) (C.response_solved zp D)

theorem actual_finite_hair_robin_threshold_dirichlet_free (B:WeylBackground P)
    (free:∀r:ℝ,0<r→C.dirichletDet (r:ℂ)≠0)
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r 4)) atTop (𝓝 0))
    {χ₀ κ:ℝ}
    (left:Tendsto (fun r:ℝ=>(C.response (r:ℂ)).re) (𝓝[>] (0:ℝ)) (𝓝 χ₀)):
    (∃!z:ℂ,0<z.re∧RealRobinMode P κ z)↔κ<χ₀:=
  C.actual_single_growing_robin_below_static_threshold B free left (C.actual_finite_hair_response_high_tail_atBot B bgQ)

end AnalyticIncomingSource
#print axioms AnalyticIncomingSource.actual_finite_hair_response_high_tail_atBot
#print axioms AnalyticIncomingSource.actual_finite_hair_robin_threshold_dirichlet_free
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
