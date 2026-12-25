import AdS4CFT3.ThermalHairHomogeneousActualStaticFamilyTangent
import AdS4CFT3.ThermalHairHomogeneousActualStaticTangentCompleteness
import AdS4CFT3.ThermalHairHomogeneousActualStaticThermalMatrix
import AdS4CFT3.ThermalHairHomogeneousStaticArealChartPotentialJets
import AdS4CFT3.ThermalHairHomogeneousStaticArealChartBFJets

/-!
# Physical chart tangent matches the actual independent global static response

A genuine differentiable static family through the
same finite-hair background, on shell in actual areal
coordinates and with the ordinary mixed radial and
parameter derivatives, must land in the actual
two-control regular static solution class. The
conserved charge is its second independent control.
Any physical static metric basis then gives its
genuine BF response and actual temperature variation
without resolving the nonlinear family globally.
This is conditional on actual chart jets and regular
tip data, and does not invent a nonlinear chart
or assume the source Jacobian invertible.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

structure PhysicalBackgroundStaticFamily {P:PhysicalWeylProblem} (t:ℝ) where
  family : StaticArealFamily P.R t (P.g:ℂ) (-1)
  lapse_eq : family.d=realLift P.d
  speed_eq : family.s=realLift P.s
  gradient_eq : family.p=realLift P.p
  force_eq : family.b=realLift P.b
  mass_eq : family.M=realLift P.M

theorem PhysicalBackgroundStaticFamily.actual_family_original_rows
    {P:PhysicalWeylProblem} (B:WeylBackground P) {t:ℝ} (C:PhysicalBackgroundStaticFamily (P:=P) t)
    {f ρ v:ℝ→ℂ} (H:C.family.PathJets f ρ v):
    StaticArealConstraintRows P.R P.g (realLift P.d) (realLift P.s) (realLift P.p)
      (realLift P.b) f ρ v (deriv v)∧
    ActualLinearKGRow P.R P.g 0 (realLift P.d) (realLift P.s) (realLift P.p)
      (realLift P.b) (realLift P.M) f ρ v (deriv v):=by
  have G:BackgroundJets P.R P.g C.family.d C.family.s C.family.p C.family.b:=by
    rw [C.lapse_eq,C.speed_eq,C.gradient_eq,C.force_eq]
    exact actual_homogeneous_background B
  simpa only [C.lapse_eq,C.speed_eq,C.gradient_eq,C.force_eq,C.mass_eq] using
    C.family.original_static_family_tangent G H

theorem PhysicalBackgroundStaticFamily.actual_family_complete_static_response
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) (M:StaticMetricBasis P)
    {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    {t:ℝ} (C:PhysicalBackgroundStaticFamily (P:=P) t)
    {f ρ v:ℝ→ℂ} (H:C.family.PathJets f ρ v)
    {a uH:ℂ} (V:Continuous v) (a0:v P.R=a)
    (Rho:Continuous ρ) (UV:Tendsto ρ atTop (𝓝 0))
    (D:Tendsto (deriv v) (𝓝[>]P.R) (𝓝 uH)):
    ∃J:ℂ,ActualStaticMetricSolution P a J (M.boundary.alpha a J) (M.boundary.beta a J) uH v ρ∧
      EqOn f (actualStaticBlackeningVariation P J v) (Ioi P.R)∧
      ∀r>P.R,staticArealCharge P.g (realLift P.d) (realLift P.s) (realLift P.p) f v r=J:=by
  obtain ⟨C1,K1⟩:=C.actual_family_original_rows B H
  obtain ⟨J,α,β,F,E,Q⟩:=A.actual_static_tangent_complete B T V a0 Rho UV D C1 K1
  obtain ⟨h,q⟩:=M.boundary.actual_BF_unique A B T F.scalar F.BF
  rw [h,q] at F
  exact ⟨J,F,E,Q⟩

theorem PhysicalBackgroundStaticFamily.actual_regular_chart_complete_response
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) (M:StaticMetricBasis P)
    {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    {t:ℝ} (C:PhysicalBackgroundStaticFamily (P:=P) t) (H:C.family.JointRegularChart)
    {a uH:ℂ} (V:Continuous C.family.fixedParamScalar) (a0:C.family.fixedParamScalar P.R=a)
    (Rho:Continuous C.family.fixedParamLapse) (UV:Tendsto C.family.fixedParamLapse atTop (𝓝 0))
    (D:Tendsto (deriv C.family.fixedParamScalar) (𝓝[>]P.R) (𝓝 uH)):
    ∃J:ℂ,ActualStaticMetricSolution P a J (M.boundary.alpha a J) (M.boundary.beta a J) uH
      C.family.fixedParamScalar C.family.fixedParamLapse∧
      EqOn C.family.fixedParamBlack (actualStaticBlackeningVariation P J C.family.fixedParamScalar) (Ioi P.R)∧
      ∀r>P.R,staticArealCharge P.g (realLift P.d) (realLift P.s) (realLift P.p)
        C.family.fixedParamBlack C.family.fixedParamScalar r=J:=by
  have G:BackgroundJets P.R P.g C.family.d C.family.s C.family.p C.family.b:=by
    rw [C.lapse_eq,C.speed_eq,C.gradient_eq,C.force_eq]
    exact actual_homogeneous_background B
  exact C.actual_family_complete_static_response A B M T (H.actual_pathJets C.family G) V a0 Rho UV D

theorem PhysicalBackgroundStaticFamily.actual_regular_chart_BF_parameter_match
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    {t:ℝ} (C:PhysicalBackgroundStaticFamily (P:=P) t) (H:C.family.JointRegularChart)
    {a J α β uH:ℂ}
    (V:ActualStaticMetricSolution P a J α β uH C.family.fixedParamScalar C.family.fixedParamLapse)
    {K0:Type*} [TopologicalSpace K0] [CompactSpace K0]
    {source:ℝ→ℂ} {source1:ℂ}
    {Bpath Cpath:ℝ→C(K0,ℂ)} {B1 C1:C(K0,ℂ)} {x:ℝ→K0} {uv:K0}
    (U:Tendsto x atTop (𝓝 uv)) (A1:HasDerivAt source source1 t)
    (Db:HasDerivAt Bpath B1 t) (Dc:HasDerivAt Cpath C1 t)
    (zero:∀ᶠ s in 𝓝 t,Cpath s uv=0)
    (ne:∀ᶠ r in atTop,dynBFLog P.mu r≠0)
    (Xeq:∀ᶠ r in atTop,∀ᶠ s in 𝓝 t,
      C.family.actualFamilyBFValue s r=source s*dynBFLog P.mu r+Bpath s (x r))
    (Neq:∀ᶠ r in atTop,∀ᶠ s in 𝓝 t,dynBFLog P.mu r*
      (C.family.actualFamilyBFNormal s r-source s)=Cpath s (x r)):
    α=source1∧β=B1 uv∧HasDerivAt (fun s=>Bpath s uv) β t:=by
  obtain ⟨Dβ,Dx,Dn⟩:=H.actual_family_strong_BF_variation C.family U A1 Db Dc zero ne Xeq Neq
  have BF:HomogeneousBFTrace P.mu P.s (masterField C.family.fixedParamScalar)
      (masterOpticalNormal (realLift P.s) C.family.fixedParamScalar (deriv C.family.fixedParamScalar)) source1 (B1 uv):=by
    constructor
    · apply Dx.congr'
      filter_upwards [eventually_gt_atTop P.R] with r hr
      rw [(actual_homogeneous_BF_readout (T.radius.trans hr) (T.speed r hr).ne'
        C.family.fixedParamScalar (deriv C.family.fixedParamScalar)).1]
      change dynBFWeight r*C.family.fixedParamScalar r-source1*dynBFLog P.mu r= _
      ring
    · apply Dn.congr'
      filter_upwards [eventually_gt_atTop P.R] with r hr
      rw [(actual_homogeneous_BF_readout (T.radius.trans hr) (T.speed r hr).ne'
        C.family.fixedParamScalar (deriv C.family.fixedParamScalar)).2] <;> rfl
  obtain ⟨e,f⟩:=homogeneous_strong_BF_pair_unique B.mupos V.BF BF
  refine ⟨e,f,?_⟩
  rwa [f]

#print axioms PhysicalBackgroundStaticFamily.actual_regular_chart_BF_parameter_match
#print axioms PhysicalBackgroundStaticFamily.actual_regular_chart_complete_response
#print axioms PhysicalBackgroundStaticFamily.actual_family_complete_static_response
end AdS4CFT3.Scalar.Thermal.Homogeneous
