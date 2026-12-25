import AdS4CFT3.D4FluxTopologicalCurrentDictionary
import AdS4CFT3.D4FluxThreeFormMultiplicity
import AdS4CFT3.D4FluxWardSphereParametrization

/-! # A directly measurable topological Ward coefficient for actual KK packets

Match the normalized current to the true oriented surface and to the
light k=2 ten and heavy k=4 singlet of the two internal curl families.
Only these fixtures need the separate three-form spectrum. -/
noncomputable section
namespace AdS4CFT3.D4FluxTopologicalCurrentDictionary
open D4FluxFiniteSphereCurrentWard (threeAmplitude twoPoint)
theorem spherical (k:ℕ) (q:ℤ) (R r Δ C c:ℝ) (P:0<r) (L:r<R):
    threeAmplitude R Δ c*D4FluxWardSphereParametrization.integrated R r=
      (unitCharge k q:ℝ)*twoPoint R Δ C ↔c=coefficient k q C := by
  rw [D4FluxWardSphereParametrization.chart_flux R r (P.trans L) P L.ne]
  exact D4FluxFiniteSphereCurrentWard.normalization R r Δ c _ C P L
theorem light_level_two (C:ℝ):D4FluxThreeFormHopfBranching.charged 2 false 0=10 ∧
    permitted 2 2 ∧coefficient 2 2 C=C/(4*Real.pi) := by
  rw [D4FluxThreeFormMultiplicity.light_charge];norm_num [permitted,coefficient,unitCharge]
theorem heavy_level_four (C:ℝ):D4FluxThreeFormHopfBranching.charged 4 true 0=1 ∧
    permitted 4 4 ∧coefficient 4 4 C=C/(4*Real.pi) := by
  rw [D4FluxThreeFormMultiplicity.heavy_charge];norm_num [permitted,coefficient,unitCharge]
end AdS4CFT3.D4FluxTopologicalCurrentDictionary
#print axioms AdS4CFT3.D4FluxTopologicalCurrentDictionary.spherical
