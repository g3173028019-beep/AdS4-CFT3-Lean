import AdS4CFT3.ThermalHairHomogeneousBackgroundBFScaledLimitCore
import AdS4CFT3.ThermalHairHomogeneousBackgroundBFNormalJet
import AdS4CFT3.ThermalHairHomogeneousLegacyQuarticMetricSecondRates

/-! # Exact leading nonlinear BF normal row coefficients on the true hyperbolic exterior

The physical compact ell limit λ+2, normalized speed S/r²→1,
and BF gradient r²p→0 imply r² A→−2. The precise second
lapse and speed rates give r²(1−D r²/S)→−1; the nonlinear
scalar term is negligible because rφ→0. Hence r² C→−9/4.
These derive the needed normal-row coefficient decay from the
original finite energy and actual Einstein–KG geometry, not an
assumed strong BF remainder.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open scoped Topology

theorem background_BF_drift_scaled_limit {P:PhysicalWeylProblem}
    (D:Tendsto P.d atTop (𝓝 1))
    (S:Tendsto (fun r=>P.s r/r^2) atTop (𝓝 1))
    (E:Tendsto (fun r=>ellR r (P.d r) (P.s r) (P.Z r) P.lam) atTop (𝓝 (P.lam+2)))
    (Q:Tendsto (fun r=>r^2*P.p r) atTop (𝓝 0))
    (sn:∀ᶠ r in atTop,P.s r≠0):
    Tendsto (fun r=>r^2*backgroundBFDrift P r) atTop (𝓝 (-2)):=
  BF_background_drift_scaled (γ:=P.g) (lam:=P.lam) D S E Q sn

theorem background_BF_mass_scaled_limit {P:PhysicalWeylProblem} {h:ℝ} {φ:ℝ→ℝ}
    (D1:Tendsto P.d atTop (𝓝 1))
    (D2:Tendsto (fun r=>r^2*(P.d r-1)) atTop (𝓝 0))
    (S1:Tendsto (fun r=>P.s r/r^2) atTop (𝓝 1))
    (S2:Tendsto (fun r=>r^2*(P.s r/r^2-1)) atTop (𝓝 (-1)))
    (V:Tendsto (fun r=>r*φ r) atTop (𝓝 0))
    (sn:∀ᶠ r in atTop,P.s r≠0):
    Tendsto (fun r=>r^2*backgroundBFMassCorrection P h φ r) atTop (𝓝 (-(9/4:ℝ))):=
  BF_background_mass_scaled (h:=h) D1 D2 S1 S2 V sn

namespace LegacyQuarticPhysicalInputs
variable {R γ lam μ t h:ℝ} {m χ φ:QBFArealChart→ℝ}
    (I:LegacyQuarticPhysicalInputs R γ lam μ t h m χ φ)
    {mom:QBFArealChart→ℝ}
    (A:QBFArealEquilibria R γ t (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h) m χ φ mom)
include I A

theorem actual_background_BF_coefficients:
    let P:=legacyQuarticProblem R γ lam μ t h m χ φ
    Tendsto (fun r=>r^2*backgroundBFDrift P r) atTop (𝓝 (-2))∧
      Tendsto (fun r=>r^2*backgroundBFMassCorrection P h (qBFFamilySlice φ t) r) atTop (𝓝 (-(9/4:ℝ))):=by
  let E:=I.ends A
  let P:=legacyQuarticProblem R γ lam μ t h m χ φ
  have sn:∀ᶠ r in atTop,P.s r≠0:=(eventually_gt_atTop R).mono fun r hr=>(E.horizon.speed r hr).ne'
  obtain ⟨V,Q⟩:=strong_BF_amplitude_rates I.scalePos I.valueBF I.normalBF
  exact ⟨background_BF_drift_scaled_limit E.lapseUV E.actual_speed_UV E.actual_ell_UV (scaled_decay_unweighted Q) sn,
    background_BF_mass_scaled_limit E.lapseUV (I.actual_lapse_second_rate A) E.actual_speed_UV
      (I.actual_speed_second_rate A) (scaled_decay_unweighted V) sn⟩

end LegacyQuarticPhysicalInputs

#print axioms LegacyQuarticPhysicalInputs.actual_background_BF_coefficients
end AdS4CFT3.Scalar.Thermal.Homogeneous
