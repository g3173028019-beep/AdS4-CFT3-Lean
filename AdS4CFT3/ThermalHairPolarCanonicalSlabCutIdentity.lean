import AdS4CFT3.ThermalHairPolarMellinBackreaction

/-! The true canonical physical chart on the short horizon slab is
literally restriction of the longer canonical chart. Hence one selected
reference width can be used by cutting every actual family horizon metric
to the same moving physical distance. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Set

variable {R b t k d₀ p₀ p₁ l B₀ U₀:ℝ} {d s p pot mass:ℝ→ℝ}

theorem canonicalSlab_cut_identity (H:HorizonLimits R k d₀ p₀ p₁ l B₀ U₀ d s p pot mass)
    (G:HorizonMetric R b k d s) (rt:R<t) (tb:t≤b):
    canonicalSlab H (G.cut rt tb)=restrictChart tb (canonicalSlab H G):=rfl

#print axioms canonicalSlab_cut_identity
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
