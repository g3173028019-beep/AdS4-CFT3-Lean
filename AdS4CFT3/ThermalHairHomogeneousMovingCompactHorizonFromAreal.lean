import AdS4CFT3.ThermalHairHomogeneousLocalMovingHorizonProfile
import AdS4CFT3.ThermalHairHomogeneousLegacyCompactOnShellRows
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Frozen compact horizon smoothness from actual physical base differentiability

There is no need to assume an independent compact derivative
for the gravity representation at an interior point of its
near-horizon window. The inverse u↦R/√u is differentiable,
and the genuine base field in the areal chart is
differentiable throughout the exterior. Local equality
transports that physical differentiability to the compact
profile at every relevant point. No regularity at the compact
boundary u=1 is postulated.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open scoped Topology

theorem legacyCompactAreal_inverse_pullback {R u:ℝ} (Rp:0<R) (up:0<u):
    physicalArealCompactCoordinate R (legacyCompactInverseAreal R u)=u:=by
  unfold physicalArealCompactCoordinate legacyCompactInverseAreal
  have sn:(Real.sqrt u)≠0:=(Real.sqrt_pos.2 up).ne'
  rw [show R/(R/Real.sqrt u)=Real.sqrt u by field_simp [Rp.ne',sn]]
  exact Real.sq_sqrt up.le

theorem legacyCompactInverseAreal_differentiable {R u:ℝ} (up:0<u):
    DifferentiableAt ℝ (legacyCompactInverseAreal R) u:=by
  unfold legacyCompactInverseAreal
  exact (hasDerivAt_const u R).differentiableAt.div (Real.hasDerivAt_sqrt up.ne').differentiableAt (Real.sqrt_pos.2 up).ne'

theorem frozenPhysicalCompactProfile_differentiable_from_areal
    {R b:ℝ} (Rp:0<R) {r:ℝ} (hr:r∈Ioo R b)
    {F:ℝ→ℂ} {Q:C(PhysicalCompactInterval,ℂ)}
    (repr:∀x∈Ioo R b,F x=Q (clampedPhysicalCompactCoordinate (physicalArealCompactCoordinate R x)))
    (D:DifferentiableAt ℝ F r):
    DifferentiableAt ℝ (frozenPhysicalCompactProfile Q) (physicalArealCompactCoordinate R r):=by
  let u:=physicalArealCompactCoordinate R r
  have U:=physicalArealCompact_mem Rp hr.1
  have ru:legacyCompactInverseAreal R u=r:=legacyCompactInverseAreal_pullback Rp (Rp.trans hr.1)
  have Dc:=legacyCompactInverseAreal_differentiable (R:=R) U.1
  have P:DifferentiableAt ℝ (F ∘ legacyCompactInverseAreal R) u:=by
    apply DifferentiableAt.comp u _ Dc
    rw [ru]
    exact D
  apply P.congr_of_eventuallyEq
  have E:∀ᶠ x in 𝓝 u,legacyCompactInverseAreal R x∈Ioo R b:=
    Dc.continuousAt.eventually (ru.symm ▸ isOpen_Ioo.mem_nhds hr)
  filter_upwards [E,Ioi_mem_nhds U.1] with x X xp
  change frozenPhysicalCompactProfile Q x=F (legacyCompactInverseAreal R x)
  rw [repr _ X,legacyCompactAreal_inverse_pullback Rp xp]
  rfl

theorem localMovingHorizonProfile_of_areal
    {t b:ℝ} {rH:ℝ→ℝ} (Rp:0<rH t) (B:rH t<b) {F:ℝ→ℝ→ℂ}
    {Q:ℝ→C(PhysicalCompactInterval,ℂ)} {Q1:C(PhysicalCompactInterval,ℂ)}
    (P:HasDerivAt Q Q1 t)
    (H:∀ᶠ s in 𝓝 t,∀r∈Ioo (rH s) b,F s r=Q s (movingPhysicalCompactCoordinate rH s r))
    (D:∀r>rH t,DifferentiableAt ℝ (F t) r):
    ∃L:LocalMovingHorizonProfile t rH F,L.path=Q∧L.jet=Q1:=by
  have S:∀r∈Ioo (rH t) b,DifferentiableAt ℝ (frozenPhysicalCompactProfile (Q t))
      (physicalArealCompactCoordinate (rH t) r):=by
    intro r hr
    exact frozenPhysicalCompactProfile_differentiable_from_areal Rp hr H.self_of_nhds (D r hr.1)
  exact ⟨⟨b,B,Q,Q1,P,H,S⟩,rfl,rfl⟩

#print axioms frozenPhysicalCompactProfile_differentiable_from_areal
#print axioms localMovingHorizonProfile_of_areal
end AdS4CFT3.Scalar.Thermal.Homogeneous
