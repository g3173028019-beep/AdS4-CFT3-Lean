import AdS4CFT3.ThermalHairHomogeneousActualStaticFamilyPhysicalMatch
import AdS4CFT3.ThermalHairHomogeneousStaticMovingHorizonDifferentialLimit
import AdS4CFT3.ThermalHairHomogeneousConstraintGeometryRealJets

/-! # The genuine nonlinear moving horizon fixes the same conserved thermal charge

The actual family blackening agrees on the open exterior with
the physical S/D. Its true radial derivative tends to k/D_H.
The true original fixed-coordinate blackening variation equals
the reconstructed static field and tends to −2J/(R D_H).
If the genuine blackening extends jointly C¹ at the old horizon,
these are the actual two partial derivatives there. Differentiating
the actual moving-horizon equation F(t,R(t))=0 therefore gives
J=kR δR/2 for the very same conserved charge of the nonlinear
family tangent, rather than requiring that identification as a
separate hypothesis. No C¹ extension is asserted for an arbitrary
nonregular chart.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem actual_background_blackening_derivative_tip
    {P:PhysicalWeylProblem} (B:WeylBackground P)
    {k d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M):
    Tendsto (deriv (fun r=>P.s r/P.d r)) (𝓝[>]P.R) (𝓝 (k/d₀)):=by
  apply ((actual_gravity_profile_tip B T).div T.lapseTip T.lapseTipPos.ne').congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  change actualGravityProfile P r/P.d r=_
  rw [actualGravityProfile_eq_physical_normal B hr]
  field_simp [(T.lapse r hr).ne']

theorem PhysicalBackgroundStaticFamily.actual_family_blackening_match
    {P:PhysicalWeylProblem} (B:WeylBackground P) {t:ℝ} (C:PhysicalBackgroundStaticFamily (P:=P) t):
    EqOn (C.family.blackening t) (realLift fun r=>P.s r/P.d r) (Ioi P.R):=by
  intro r hr
  have d:C.family.d r≠0:=by rw [C.lapse_eq];exact Complex.ofReal_ne_zero.mpr (B.lapse r hr)
  rw [←C.family.black_eq d,C.lapse_eq,C.speed_eq]
  unfold black realLift
  push_cast
  rfl

theorem PhysicalBackgroundStaticFamily.actual_family_radial_blackening_tip
    {P:PhysicalWeylProblem} (B:WeylBackground P) {t:ℝ} (C:PhysicalBackgroundStaticFamily (P:=P) t)
    {k d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M):
    Tendsto (deriv (C.family.blackening t)) (𝓝[>]P.R) (𝓝 ((k/d₀:ℝ):ℂ)):=by
  have E:=Complex.continuous_ofReal.continuousAt.tendsto.comp (actual_background_blackening_derivative_tip B T)
  have F:=C.actual_family_blackening_match B
  have G:=actual_real_constraint_first_jets B.geom
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have D:DifferentiableAt ℝ (fun x=>P.s x/P.d x) r:=
    (G.speed r hr).differentiableAt.div (G.lapse r hr).differentiableAt (T.lapse r hr).ne'
  have eq: C.family.blackening t=ᶠ[𝓝 r] realLift (fun x=>P.s x/P.d x):=
    by filter_upwards [Ioi_mem_nhds (show P.R<r from hr)] with x hx using F hx
  rw [Filter.EventuallyEq.deriv_eq eq]
  exact D.hasDerivAt.ofReal_comp.deriv.symm

theorem PhysicalBackgroundStaticFamily.actual_nonlinear_moving_horizon_charge
    {P:PhysicalWeylProblem} (B:WeylBackground P) {t:ℝ} (C:PhysicalBackgroundStaticFamily (P:=P) t)
    {k d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    {a J α β uH:ℂ}
    (V:ActualStaticMetricSolution P a J α β uH C.family.fixedParamScalar C.family.fixedParamLapse)
    (F:EqOn C.family.fixedParamBlack (actualStaticBlackeningVariation P J C.family.fixedParamScalar) (Ioi P.R))
    {rH:ℝ→ℝ} {δR:ℝ} (r0:rH t=P.R) (r1:HasDerivAt rH δR t)
    (H:ContDiffAt ℝ 1 (fun x:ℝ×ℝ=>C.family.blackening x.1 x.2) (t,P.R))
    (zero:∀ᶠ s in 𝓝 t,C.family.blackening s (rH s)=0):
    J=((k*P.R*δR/2:ℝ):ℂ):=by
  have L:=actual_static_blackening_variation_tip B T V.scalar
  have f0:Tendsto C.family.fixedParamBlack (𝓝[>]P.R) (𝓝 (-2*J/((P.R:ℂ)*(d₀:ℂ)))):=by
    apply L.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (F hr).symm
  have E:=moving_horizon_derivative_from_partial_limits r0 r1 H f0 (C.actual_family_radial_blackening_tip B T)
  have Z:=E.unique ((hasDerivAt_const t (0:ℂ)).congr_of_eventuallyEq zero)
  have Rn:(P.R:ℂ)≠0:=Complex.ofReal_ne_zero.mpr T.radius.ne'
  have Dn:(d₀:ℂ)≠0:=Complex.ofReal_ne_zero.mpr T.lapseTipPos.ne'
  simp only [Complex.real_smul,Complex.ofReal_div] at Z
  push_cast
  field_simp [Rn,Dn] at Z ⊢
  linear_combination -Z

#print axioms PhysicalBackgroundStaticFamily.actual_nonlinear_moving_horizon_charge
end AdS4CFT3.Scalar.Thermal.Homogeneous
