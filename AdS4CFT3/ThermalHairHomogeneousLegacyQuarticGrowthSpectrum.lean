import AdS4CFT3.ThermalHairHomogeneousLegacyQuarticCanonicalResponse
import AdS4CFT3.ThermalHairHomogeneousActualPhysicalCount

/-! # Complete actual exceptional homogeneous spectrum of the original quartic geometry

Apply the previously constructed exact physical regular-mode/source
correspondence and all positive root bounds to the canonical response
of the original family itself. The optical normalization is now an
output and every original physical homogeneous growing frequency
lies in a bounded interval of strictly positive real exponents.
The exact Robin interlacing count uses that very same static
J=0 continuation. The independent static thermal basis remains
separate and does not replace it.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency

namespace LegacyQuarticCanonicalResponse
variable {R γ lam μ t h:ℝ} {m χ φ:QBFArealChart→ℝ}
    {I:LegacyQuarticPhysicalInputs R γ lam μ t h m χ φ}
    (C:LegacyQuarticCanonicalResponse I)

theorem actual_homogeneous_physical_spectrum (κ:ℝ):
    let P:=legacyQuarticProblem R γ lam μ t h m χ φ
    (physicalHomogeneousDirichletGrowth P C.τ).Finite∧(physicalHomogeneousRobinGrowth P C.τ κ).Finite∧
      ∃e b:ℝ,0<e∧0<b∧∀z∈(physicalHomogeneousDirichletGrowth P C.τ)∪(physicalHomogeneousRobinGrowth P C.τ κ),
        z.im=0∧e≤z.re∧z.re<b:=by
  obtain ⟨D,G⟩:=C.J.complete_physical_growth_source_sets C.background C.horizon κ
  dsimp only
  rw [D,G]
  exact C.J.actual_complete_finite_growth_spectra C.background C.horizon κ

theorem actual_homogeneous_Robin_count (κ:ℝ):
    let P:=legacyQuarticProblem R γ lam μ t h m χ φ
    ∃FD:(physicalHomogeneousDirichletGrowth P C.τ).Finite,
    ∃FR:(physicalHomogeneousRobinGrowth P C.τ κ).Finite,
      FR.toFinset.card=FD.toFinset.card+
      (if C.J.α 0=0 then 1 else if κ<(actualDirichletResponse C.J.α C.J.β 0).re then 1 else 0):=
  C.J.actual_exact_physical_Robin_growth_count C.background C.horizon κ

end LegacyQuarticCanonicalResponse

#print axioms LegacyQuarticCanonicalResponse.actual_homogeneous_physical_spectrum
#print axioms LegacyQuarticCanonicalResponse.actual_homogeneous_Robin_count
end AdS4CFT3.Scalar.Thermal.Homogeneous
