import AdS4CFT3.ThermalHairVariationalBoundary
import AdS4CFT3.ThermalHairConstraintCore
/-!
# Dilation at the physical hairy exterior

This bridge specializes the independently verified nonlinear BF mass-constraint
identity to the genuine quasi-local areal mass of the constructed AdS family.
The equality of coordinates is definitional, but the metric falloff, scalar
data and mass equation used here are nontrivial earlier project results.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qRadialCut (μ γ : ℝ) (M φ : ℝ → ℝ) (r : ℝ) : ℝ :=
  M r/γ + (3/4-1/(2*qRadLog μ r))*(qRadBF φ r)^2

lemma qRadLocalCoeff_D {μ r : ℝ} (U : 0 < μ) (P : 0 < r)
    (L : qRadLog μ r ≠ 0) :
    HasDerivAt (fun x => (3/4:ℝ)-1/(2*qRadLog μ x))
      (1/(2*r*(qRadLog μ r)^2)) r := qBFCutCoeff_jet 1 U P L

lemma qSourceWeight_sq {r : ℝ} (P : 0 < r) : (r^(3/2:ℝ))^2 = r^3 :=
  qBFPowerSquare P

/-- Varying a cutoff fractionally produces a nonzero residual precisely
when the inverse-log coefficient is mistuned and a source is present. -/
theorem actual_cutoff_dilation_anomaly
    {g γ μ b : ℝ} {R a c : ℝ → ℝ} {y : ℝ → QSY} (k : ℝ)
    (P : QHairPath g γ R a c y b) (ON : QOnPath g γ R a c y b)
    (U : 0 < μ) (Y : γ ≠ 0) :
    Tendsto (fun r => r * deriv (qBFLocalEnergy k μ γ
      (qWPM g γ R a c y b) (qWPV R a y b)) r) atTop
      (𝓝 ((1-k)*(qFamilyAlpha R a b)^2/2)) := by
  obtain ⟨B,F⟩ := qPhysical_BF_data P.radius U (a b) (y b).1
  obtain ⟨_,G⟩ := qHairPath_uvGeometry P U
  refine bf_constraint_dilational_anomaly (g:=g) (F:=qAF (qWPM g γ R a c y b)) k Y U ?_ B F G
  filter_upwards [eventually_gt_atTop (R b)] with r h
  exact ⟨ON.scalar r h,ON.mass r h⟩

/-- A fractional motion of the UV cutoff contributes zero energy flux
in the physical coefficient-one scheme. It need not vanish at finite r. -/
theorem actual_cutoff_dilation_vanishes
    {g γ μ b : ℝ} {R a c : ℝ → ℝ} {y : ℝ → QSY}
    (P : QHairPath g γ R a c y b) (ON : QOnPath g γ R a c y b)
    (U : 0 < μ) (Y : γ ≠ 0) :
    Tendsto (fun r => r * deriv (qRadialCut μ γ
      (qWPM g γ R a c y b) (qWPV R a y b)) r) atTop (𝓝 0) := by
  have H := actual_cutoff_dilation_anomaly 1 P ON U Y
  change Tendsto (fun r => r*deriv (qBFLocalEnergy 1 μ γ (qWPM g γ R a c y b) (qWPV R a y b)) r) atTop (𝓝 0)
  simpa only [sub_self,zero_mul,zero_div] using H

#print axioms actual_cutoff_dilation_anomaly
end
end AdS4CFT3.Scalar.Thermal
