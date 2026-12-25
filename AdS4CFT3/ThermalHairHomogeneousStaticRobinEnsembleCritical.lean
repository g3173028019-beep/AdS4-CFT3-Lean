import AdS4CFT3.ThermalHairHomogeneousStaticRobinEnsembleMatrix

/-! The actual radial Maxwell reciprocity determines the precise
separation of canonical and fixed-radius Robin critical couplings. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
namespace StaticMetricBasis
variable {P:PhysicalWeylProblem} (M:StaticMetricBasis P)
theorem actual_thermal_reciprocity_rewrite {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M):
    M.temperatureScalar A.k d₀ l p₀=(P.g:ℂ)*((staticHawkingTemperature A.k:ℝ):ℂ)*M.scalarChargeBFDet:=by
  rw [M.actual_temperature_scalar_reciprocity A B T (0:ℝ)]
  unfold scalarChargeBFDet StaticBoundaryMatrix.robinScalar StaticBoundaryMatrix.robinThermal
  ring

theorem actual_ensemble_Robin_critical_difference
    {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ) (B:WeylBackground P)
    {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    (an:M.boundary.αa≠0) (dn:M.thermalDirichletDet A.k d₀ l p₀≠0):
    M.canonicalCriticalRobin A.k d₀ l p₀-M.constrainedCriticalRobin=
      -(P.g:ℂ)*((staticHawkingTemperature A.k:ℝ):ℂ)*M.scalarChargeBFDet^2/
        (M.boundary.αa*M.thermalDirichletDet A.k d₀ l p₀):=by
  let C:=M.robinControls A.k d₀ l p₀
  have E:=C.critical_difference an dn (c:=(P.g:ℂ)*((staticHawkingTemperature A.k:ℝ):ℂ))
    (M.actual_thermal_reciprocity_rewrite A B T)
  change C.canonicalCritical-C.constrainedCritical=-(P.g:ℂ)*((staticHawkingTemperature A.k:ℝ):ℂ)*C.W^2/(C.αa*C.dirDet)
  rw [E]
  ring

theorem actual_ensemble_Robin_critical_iff_equal
    {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ) (B:WeylBackground P)
    {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    (an:M.boundary.αa≠0) (dn:M.thermalDirichletDet A.k d₀ l p₀≠0):
    M.canonicalCriticalRobin A.k d₀ l p₀=M.constrainedCriticalRobin↔M.scalarChargeBFDet=0:=by
  have t:((staticHawkingTemperature A.k:ℝ):ℂ)≠0:=by
    apply Complex.ofReal_ne_zero.mpr
    unfold staticHawkingTemperature
    exact div_ne_zero T.gravity.ne' (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  exact (M.robinControls A.k d₀ l p₀).critical_equal_iff an dn
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr B.gpos.ne') t) (M.actual_thermal_reciprocity_rewrite A B T)

theorem actual_canonical_det_at_constrained_zero
    {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ) (B:WeylBackground P)
    {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    {κ:ℝ} (Z:M.boundary.robinScalar κ=0):
    (M.thermalSourceMatrix A.k d₀ l p₀ κ).det=
      (P.g:ℂ)*((staticHawkingTemperature A.k:ℝ):ℂ)*M.boundary.αa*(M.boundary.robinThermal κ)^2:=by
  exact (M.robinControls A.k d₀ l p₀).canonical_det_on_constrained_zero
    (M.actual_thermal_reciprocity_rewrite A B T) Z

end StaticMetricBasis

#print axioms StaticMetricBasis.actual_ensemble_Robin_critical_difference
#print axioms StaticMetricBasis.actual_canonical_det_at_constrained_zero
end AdS4CFT3.Scalar.Thermal.Homogeneous
