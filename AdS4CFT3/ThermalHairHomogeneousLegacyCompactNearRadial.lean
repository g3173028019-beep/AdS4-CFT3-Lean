import AdS4CFT3.ThermalHairHomogeneousLegacyCompactOnShellAreal

/-! # Actual radial differentiability for nearby parameters of a moving compact family

The weak ordinary areal first-jet interface requires only
base radial differentiability. To use the exact quotient rule
for the nonlinear gravity profile at nearby parameters one
needs actual radial differentiation there. The original
compact family has its physical compact derivative on the
moving exterior, which immediately supplies this condition
for its ordinary areal mass, lapse and scalar slices.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter
open scoped Topology

theorem LegacyCompactRadialFamilyFirstJet.nearby_areal_radial_differentiability
    {t:ℝ} {F G:ℝ→ℝ→ℝ} (C:LegacyCompactRadialFamilyFirstJet t F G)
    {R:ℝ→ℝ} (D:ContinuousAt R t) (Rp:0<R t) {r:ℝ} (hr:R t<r):
    ∀ᶠ s in 𝓝 t,DifferentiableAt ℝ (qBFFamilySlice (legacyCompactChart R F) s) r:=by
  have rr:R t<r:=hr
  filter_upwards [C.radial,D.eventually (Ioi_mem_nhds Rp),D.eventually (Iio_mem_nhds hr)] with s H rs sr
  have U:=physicalArealCompact_mem rs sr
  have Ur:=legacyCompactArealRadial_jet (R:=R s) (Rp.trans hr).ne'
  change DifferentiableAt ℝ (F s ∘ physicalArealCompactCoordinate (R s)) r
  exact ((H _ U).comp r Ur).differentiableAt

theorem LegacyCompactOnShellFamily.nearby_areal_mass_differentiability
    {γ t:ℝ} {V v1 v2:ℝ→ℝ} {R:ℝ→ℝ}
    {m χ φ P dm dχ dφ dP:ℝ→ℝ→ℝ}
    (C:LegacyCompactOnShellFamily γ t V v1 v2 R m χ φ P dm dχ dφ dP)
    (D:ContinuousAt R t) (Rp:0<R t):
    ∀r>R t,∀ᶠ s in 𝓝 t,DifferentiableAt ℝ (qBFFamilySlice (legacyCompactChart R m) s) r:=
  fun r hr=>C.mass.nearby_areal_radial_differentiability D Rp hr

#print axioms LegacyCompactOnShellFamily.nearby_areal_mass_differentiability
end AdS4CFT3.Scalar.Thermal.Homogeneous
