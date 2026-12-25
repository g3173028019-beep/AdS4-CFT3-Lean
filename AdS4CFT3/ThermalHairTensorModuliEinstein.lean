import AdS4CFT3.ThermalHairTensorModuliIntrinsic
import AdS4CFT3.ThermalHairTensorModuliAreal
import AdS4CFT3.ThermalHairPolarCurvatureBalance

/-!
# Matching the genuine compact TT mode to the four-dimensional EKG equation

Angular stress is the metric multiple Lg_ij in trace-reversed conventions.
Differentiating inverse and covariant factors removes Lh_ij from the
physical mixed pressure, with no new matter anisotropic-stress source.
The *value* of L on the archived hairy solution is established by the
original angular Einstein equation, and is not an independent assumption
about a tensor potential.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.TensorModuli
open AxialGeometry HorizonVector Set Filter
open scoped Topology
variable {Γ : Type*} {T : Γ→DeckMap} {F : Form}

theorem actual_projection {r : ℝ} (hr : r≠0) (M : Mode T F) (y x H : ℝ)
    (dr dh : V1) (Ddr Dh : V2) (i j : I) :
    let L:=Real.exp y;let ej:=chartTensorJet L (F.jet y x) H dh
    let intr:=fun a b=>unitSlot L a*unitSlot L b*intrinsicRicci F y x a b
    fiberVariation r dr Ddr ej Dh intr i j-
      2*backgroundAngular (-1) r dr Ddr*H*ej.T i j =
      -(radialTensorLoad r dr ej Dh)*ej.T i j := by
  let L:=Real.exp y;let ej:=chartTensorJet L (F.jet y x) H dh
  have J:=true_transverse_jet (Real.exp_ne_zero y) (F.jet y x) H dh (M.transverse y x)
  apply massless_projection hr J
  intro a b
  rw [actual_intrinsic_ricci M]
  dsimp [chartTensorJet,ortho,sectionTensor];ring

/-- Direct areal-coordinate evaluation of □_o r. Its lapse derivative
drops out, but the factor 1/D does not. -/
lemma box_radius {d s : ℝ} (dn : d≠0) (sn : s≠0) (dp sp : ℝ) :
    Polar.orbitGamma d s dp sp 1 0 0/(d*s)-
      s/d*Polar.orbitGamma d s dp sp 1 1 1=sp/d := by
  simp [Polar.orbitGamma];field_simp;ring

def actualPressure (D S : ℝ→ℝ) (r : ℝ) := -1-r*(deriv S r/D r)-S r/D r

lemma original_pressure {g γ R : ℝ} {D S Φ : ℝ→ℝ}
    (A : QPolarBackData g γ R D S Φ) {r : ℝ} (e : R<r) :
    actualPressure D S r=r^2*qPolarMultiplier g γ Φ r := by
  have h:=A.angular r e
  unfold actualPressure
  field_simp [(A.lapse r e).ne']
  linear_combination -h

/-- The hyperbolic chart components of the four-dimensional tensor
residual, including the intrinsic-curvature term before its cancellation. -/
def geometricSource (F : Form) (y x : ℝ) (i j : I) (D S : ℝ→ℝ)
    (r : ℝ) (z : ℂ) (h : ℝ→ℂ) :=
  -coordinateLoad (D r) (S r) (deriv D r) (deriv S r) r z (h r) (deriv h r) (deriv (deriv h) r)*
    (entry (sectionTensor F y x) i j:ℂ)+h r*((intrinsicRicci F y x i j:ℂ)+2*(entry (sectionTensor F y x) i j:ℂ))

theorem compact_metric_einstein {R k D0 : ℝ} {D S τ : ℝ→ℝ} {h : ℝ→ℂ} {z : ℂ}
    (G : Shear.ArealData R k D0 D S τ) (W : Wave R S z h)
    (lapse : ∀ r,R<r → D r≠0) (M : Mode T F) {r : ℝ} (e : R<r)
    (y x : ℝ) (i j : I) : geometricSource F y x i j D S r z h=0 := by
  rw [geometricSource,coordinates_solve_einstein G W lapse e,actual_intrinsic_ricci M]
  push_cast;ring

#print axioms actual_projection
#print axioms compact_metric_einstein
end AdS4CFT3.Scalar.Thermal.TensorModuli
