import AdS4CFT3.ThermalHairHomogeneousActualFamilyGravityReadouts

/-! # True gravity partial-derivative limits of the original nonlinear family

The genuine radial gravity derivative has the finite physical slope
2D_H/R²−2k l. The genuine Eulerian parameter derivative has the
actual finite D δF′+Kρ readout of the regular static metric, including
the independent thermal J. These are limits along the same original
family profiles on the open exterior; an ordinary moving-horizon
derivative will follow under the explicit joint C¹ tip extension.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem PhysicalBackgroundStaticFamily.actual_family_gravity_radial_tip
    {P:PhysicalWeylProblem} (B:WeylBackground P) {t:ℝ}
    (C:PhysicalBackgroundStaticFamily (P:=P) t)
    {k d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M):
    Tendsto (deriv (fun r=>C.family.actualGravityFamily (t,r))) (𝓝[>]P.R)
      (𝓝 ((2*d₀/P.R^2-2*k*l:ℝ):ℂ)):=by
  have L:=Complex.continuous_ofReal.continuousAt.tendsto.comp (actual_gravity_profile_radial_slope_tip B T)
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have E:(fun x=>C.family.actualGravityFamily (t,x))=ᶠ[𝓝 r] realLift (actualGravityProfile P):=by
    filter_upwards [Ioi_mem_nhds (show P.R<r from hr)] with x hx
    exact C.actual_family_gravity_match B hx
  rw [E.deriv_eq]
  exact (actual_gravity_profile_jet B hr).differentiableAt.hasDerivAt.ofReal_comp.deriv.symm

theorem PhysicalBackgroundStaticFamily.actual_family_gravity_eulerian_tip
    {P:PhysicalWeylProblem} (B:WeylBackground P) {t:ℝ}
    (C:PhysicalBackgroundStaticFamily (P:=P) t)
    {k d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    {a J α β uH:ℂ}
    (V:ActualStaticMetricSolution P a J α β uH C.family.fixedParamScalar C.family.fixedParamLapse)
    (F:EqOn C.family.fixedParamBlack (actualStaticBlackeningVariation P J C.family.fixedParamScalar) (Ioi P.R)):
    let fH:= -2*J/((P.R:ℂ)*(d₀:ℂ))
    Tendsto C.family.actualGravityEulerianVariation (𝓝[>]P.R)
      (𝓝 ((d₀:ℂ)*(-fH/(P.R:ℂ)-fH*(l:ℂ)-2*(P.g:ℂ)*(P.R:ℂ)*(B₀:ℂ)*a)+
        (k:ℂ)*C.family.fixedParamLapse P.R)):=by
  have L:=V.actual_fixed_coordinate_gravity_variation_tip B T
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (C.actual_family_gravity_variation_match B F hr).symm

#print axioms PhysicalBackgroundStaticFamily.actual_family_gravity_radial_tip
#print axioms PhysicalBackgroundStaticFamily.actual_family_gravity_eulerian_tip
end AdS4CFT3.Scalar.Thermal.Homogeneous
