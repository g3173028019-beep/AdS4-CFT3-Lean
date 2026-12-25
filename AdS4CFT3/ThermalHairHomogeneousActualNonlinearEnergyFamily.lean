import AdS4CFT3.ThermalHairHomogeneousActualStaticFamilyPhysicalMatch
import AdS4CFT3.ThermalHairHomogeneousStaticArealChartEnergyJet
import AdS4CFT3.ThermalHairHomogeneousActualStaticRenEnergy

/-! # True nonlinear renormalized energy derivative on the same physical static family

The earlier physical cutoff limit is the ordinary derivative of the
nonlinear renormalized energy when the family has a differentiable
compact energy profile. This uses the actual original static family
tangent (true Eulerian scalar and blackening derivatives), the true
strong background/variation BF pair, and its conserved thermal charge.
No separate first-law differential is assumed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open scoped Topology

theorem PhysicalBackgroundStaticFamily.actual_nonlinear_renormalized_energy_derivative
    {P:PhysicalWeylProblem} (B:WeylBackground P)
    {t:ℝ} (C:PhysicalBackgroundStaticFamily (P:=P) t) (H:C.family.JointRegularChart)
    {a J α β A D uH:ℂ}
    (Bg:HomogeneousBFTrace P.mu P.s (masterField (C.family.scalar t))
      (masterOpticalNormal (realLift P.s) (C.family.scalar t) (realLift P.p)) α β)
    (V:ActualStaticMetricSolution P a J A D uH C.family.fixedParamScalar C.family.fixedParamLapse)
    (charge:∀r>P.R,staticArealCharge P.g (realLift P.d) (realLift P.s) (realLift P.p)
      C.family.fixedParamBlack C.family.fixedParamScalar r=J)
    {K0:Type*} [TopologicalSpace K0] [CompactSpace K0]
    {Q:ℝ→C(K0,ℂ)} {Q1:C(K0,ℂ)} {x:ℝ→K0} {uv:K0}
    (U:Tendsto x atTop (𝓝 uv)) (Dq:HasDerivAt Q Q1 t)
    (E:∀ᶠ r in atTop,∀ᶠ s in 𝓝 t,C.family.actualFamilyCutoffEnergy P s r=Q s (x r)):
    HasDerivAt (fun s=>Q s uv) (J/(P.g:ℂ)-β*A) t∧
      Tendsto (C.family.actualFamilyCutoffEnergy P t) atTop (𝓝 (Q t uv)):=by
  have T:=actual_static_renormalized_energy_variation_limit B Bg V.BF charge
  exact H.actual_nonlinear_energy_derivative_from_cutoff C.family P U Dq E T

#print axioms PhysicalBackgroundStaticFamily.actual_nonlinear_renormalized_energy_derivative
end AdS4CFT3.Scalar.Thermal.Homogeneous
