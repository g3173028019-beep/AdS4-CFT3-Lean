import AdS4CFT3.ThermalHairHomogeneousLegacyCompactReducedQuarticFamily

/-! # True ordinary exterior scalar differentiability uniformly on nearby moving tails

The reconstructed original compact scalar gradient is the
actual radial derivative on every compact interior point.
For each nearby physical parameter, the entire exterior
maps into u∈(0,1). Hence its true areal scalar derivative
exists throughout that moving exterior. This is the
physical radial derivative used when constructing the
strong BF normal from the actual UV value profile.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter
open scoped Topology

theorem LegacyCompactReducedQuarticFamily.actual_nearby_exterior_scalar_radial
    {γ t h:ℝ} {R:ℝ→ℝ} {m χ φ gφ:ℝ→ℝ→ℝ}
    (Q:LegacyCompactReducedQuarticFamily γ t h R m χ φ gφ)
    (D:ContinuousAt R t) (Rp:0<R t):
    ∀ᶠ s in 𝓝 t,∀r>R s,DifferentiableAt ℝ (qBFFamilySlice (legacyCompactChart R φ) s) r:=by
  filter_upwards [D.eventually (Ioi_mem_nhds Rp),Q.scalar] with s rs H
  intro r hr
  have U:=physicalArealCompact_mem rs hr
  change DifferentiableAt ℝ (φ s ∘ physicalArealCompactCoordinate (R s)) r
  exact ((H _ U).comp r (legacyCompactArealRadial_jet (rs.trans hr).ne')).differentiableAt

#print axioms LegacyCompactReducedQuarticFamily.actual_nearby_exterior_scalar_radial
end AdS4CFT3.Scalar.Thermal.Homogeneous
