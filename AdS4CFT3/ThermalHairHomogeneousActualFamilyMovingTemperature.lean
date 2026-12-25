import AdS4CFT3.ThermalHairHomogeneousActualFamilyGravityPartialLimits

/-! # Ordinary Hawking temperature derivative equals the actual canonical two-control response

The true static family's moving horizon is a zero of its actual
blackening. Its independent thermal charge is therefore fixed by
the actual radius derivative J=kRδR/2. Joint C¹ extension of the
true gravity profile makes the ordinary moving-horizon temperature
derivative equal to the sum of the already computed Eulerian and
radial partial limits. Comparing with the actual static temperature
matrix identifies their exact numerical value. No fixed-radius
replacement for the moving horizon is made.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem true_horizon_charge_ratio
    {R k δR:ℝ} (Rn:R≠0) (kn:k≠0) {J:ℂ} (J0:J=((k*R*δR/2:ℝ):ℂ)):
    2*J/((k:ℂ)*(R:ℂ))=(δR:ℂ):=by
  rw [J0]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Rn,Complex.ofReal_ne_zero.mpr kn] <;> ring

theorem PhysicalBackgroundStaticFamily.actual_nonlinear_temperature_derivative
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) (M:StaticMetricBasis P) {t:ℝ}
    (C:PhysicalBackgroundStaticFamily (P:=P) t) (H:C.family.JointRegularChart)
    {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    {a J α β uH:ℂ}
    (V:ActualStaticMetricSolution P a J α β uH C.family.fixedParamScalar C.family.fixedParamLapse)
    (F:EqOn C.family.fixedParamBlack (actualStaticBlackeningVariation P J C.family.fixedParamScalar) (Ioi P.R))
    {rH:ℝ→ℝ} {δR:ℝ} (r0:rH t=P.R) (r1:HasDerivAt rH δR t)
    (tip:ContDiffAt ℝ 1 (fun x:ℝ×ℝ=>C.family.blackening x.1 x.2) (t,P.R))
    (zero:∀ᶠ s in 𝓝 t,C.family.blackening s (rH s)=0)
    (K:ContDiffAt ℝ 1 C.family.actualGravityFamily (t,P.R)):
    J=((A.k*P.R*δR/2:ℝ):ℂ)∧
    HasDerivAt (fun s=>C.family.actualGravityFamily (s,rH s)/(4*(Real.pi:ℂ)))
      (M.temperature A.k d₀ l p₀ a J) t:=by
  have J0:=C.actual_nonlinear_moving_horizon_charge B T V F r0 r1 tip zero
  have ratio:=true_horizon_charge_ratio T.radius.ne' T.gravity.ne' J0
  have G:BackgroundJets P.R (P.g:ℂ) C.family.d C.family.s C.family.p C.family.b:=by
    rw [C.lapse_eq,C.speed_eq,C.gradient_eq,C.force_eq]
    exact actual_homogeneous_background B
  have U:=C.actual_family_gravity_eulerian_tip B T V F
  have N:=C.actual_family_gravity_radial_tip B T
  have dt:=H.actual_temperature_family_derivative C.family G r0 r1 K U N
  have F0:=V.actual_fixed_coordinate_gravity_variation_tip B T
  have N0:=Complex.continuous_ofReal.continuousAt.tendsto.comp (actual_gravity_profile_radial_slope_tip B T)
  have L:=(F0.add (N0.mul_const (δR:ℂ))).div_const (4*(Real.pi:ℂ))
  have M0:=M.actual_temperature_trace A B T V
  rw [ratio] at M0
  have E:=tendsto_nhds_unique L M0
  refine ⟨J0,dt.congr_deriv ?_⟩
  simpa only [Complex.real_smul,mul_comm] using E

#print axioms PhysicalBackgroundStaticFamily.actual_nonlinear_temperature_derivative
end AdS4CFT3.Scalar.Thermal.Homogeneous
