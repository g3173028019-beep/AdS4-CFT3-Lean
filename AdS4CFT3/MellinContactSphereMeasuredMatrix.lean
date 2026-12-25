import AdS4CFT3.MellinContactSphereOriginalIntegral
import AdS4CFT3.MellinContactSphereActualBarnes
import AdS4CFT3.MellinOrbifoldMixedContactLocalization
/-! # Four measured double-contour entries in the localization ambiguity matrix -/
namespace AdS4CFT3.MellinContactSphereMeasuredMatrix
open MeasureTheory Real
open MellinContactSpherePolynomialProjection (Term published)
open MellinContactSphereOriginalIntegral (project area)
noncomputable section
theorem original_integrals (c:Term):
    Integrable (MellinContactSphereOriginalIntegral.actual c) area ∧
      project (MellinContactSphereOriginalIntegral.actual c)=((published c:ℝ)*π^2:ℝ):=
  MellinContactSphereOriginalIntegral.true_sphere MellinContactSphereActualBarnes.actual c
def massCombination (a:MellinKOneFiniteContactFrame.Coeff):ℂ:=
  let M:=fun c=>project (MellinContactSphereOriginalIntegral.actual c)
  (a.b4*M .four+a.b6*M .six+a.b7*M .seven+a.b8*M .eight)*((π^2/2048:ℝ):ℂ)
theorem localization_row (a:MellinKOneFiniteContactFrame.Coeff):
    massCombination a=((MellinKOneFiniteContactFrame.mass a:ℝ)*π^4:ℝ):=by
  unfold massCombination
  simp only [(original_integrals _).2]
  unfold MellinKOneFiniteContactFrame.mass
  norm_num [published] <;> push_cast <;> ring
#print axioms localization_row
end
end AdS4CFT3.MellinContactSphereMeasuredMatrix
