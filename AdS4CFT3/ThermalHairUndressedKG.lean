import AdS4CFT3.ThermalHairIsoAreaBranch
import AdS4CFT3.ThermalHairJacobiOnShell

/-!
# Eliminate the parameter lapse before differentiating a static family

The undressed momentum H=r²Fφ′ satisfies
H′=r²V′−γr φ′² H as a consequence of the genuine EKG equations.
Both H and its right hand side are functions only of the mass,
scalar and one radial derivative. This permits local Banach-family
differentiation without needing joint C² dependence of the lapse.
Once the fixed-area mass charge is zero the differentiated equation
is exactly the self-adjoint coupled Jacobi equation with its
gravitational correction.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qUndressedP (F φ : ℝ → ℝ) (r : ℝ) : ℝ := r^2*F r*deriv φ r

def qUndressedLoad (g γ : ℝ) (M φ : ℝ → ℝ) (r : ℝ) : ℝ :=
  r^2*qPotentialD g (φ r)-γ*r*(deriv φ r)^2*qUndressedP (qAF M) φ r

def qUndressedDelta (F φ m w : ℝ → ℝ) (r : ℝ) : ℝ :=
  r^2*F r*deriv w r-2*r*m r*deriv φ r

def qUndressedResponse (g γ : ℝ) (F φ m w : ℝ → ℝ) (r : ℝ) : ℝ :=
  r^2*qBFQuarticCurvature g (φ r)*w r-γ*r*(deriv φ r)^2*qUndressedDelta F φ m w r-
    2*γ*r*deriv φ r*deriv w r*qUndressedP F φ r

lemma qAreal_jacobi_background {g γ R : ℝ} {M χ φ : ℝ → ℝ} (A : QArealExterior g γ R M χ φ) :
    QBFJacobiBackground R γ (fun r => Real.exp (-(χ r))) (qAF M) φ (fun r => qPotentialD g (φ r)) := by
  refine ⟨?_,A.scalar₂,?_⟩
  · intro r p; apply (A.lapse r p).neg.exp.congr_deriv
    simp only [Pi.neg_apply,qChiPrime]; ring
  · intro r p; exact qKGSurface_jet A p

/-- Differentiating the undressed momentum itself in the physical
radial variable uses only the original nonlinear KG and lapse equations. -/
theorem qAreal_undressed_jet {g γ R r : ℝ} {M χ φ : ℝ → ℝ}
    (A : QArealExterior g γ R M χ φ) (p : R<r) :
    HasDerivAt (qUndressedP (qAF M) φ) (qUndressedLoad g γ M φ r) r := by
  have D := ((A.lapse r p).exp.fun_mul (qKGSurface_jet A p))
  have E : qUndressedP (qAF M) φ =ᶠ[𝓝 r] (fun x => Real.exp (χ x)*qKGSurface M χ φ x) := by
    apply Eventually.of_forall; intro x
    unfold qKGSurface qUndressedP
    dsimp only
    rw [Real.exp_neg]; field_simp [Real.exp_ne_zero _] <;> ring
  apply (D.congr_of_eventuallyEq E).congr_deriv
  unfold qUndressedLoad qUndressedP qKGSurface qChiPrime
  simp only [Real.exp_neg]; field_simp [Real.exp_ne_zero _] <;> ring

/-- A neutral mass perturbation is sufficient for exact cancellation
of the undressed radial-momentum correction. The converse statement
would generally fail for a moving horizon carrying nonzero charge. -/
lemma qUndressed_neutral_split {γ r : ℝ} {D F φ m w : ℝ → ℝ}
    (N : m r=γ*qUndressedP F φ r*w r) :
    qBFRadialMomentum D F w r=D r*qUndressedDelta F φ m w r+qBFBackreactionWeight γ D F φ r*w r := by
  unfold qUndressedDelta qBFBackreactionWeight qBFRadialMomentum
  rw [N]; unfold qUndressedP; ring

/-- Restore the *background* lapse, but never vary it in the parameter.
The cross term from the nonlinear lapse constraint cancels the
derivative of the backreaction correction to the momentum. -/
theorem neutral_undressed_to_jacobi {R g γ : ℝ} {D F φ m w : ℝ → ℝ}
    (A : QBFJacobiBackground R γ D F φ (fun r => qPotentialD g (φ r)))
    (N : ∀ r, R<r → m r=γ*qUndressedP F φ r*w r)
    (W : ∀ r, R<r → DifferentiableAt ℝ w r)
    (H : ∀ r, R<r → HasDerivAt (qUndressedDelta F φ m w) (qUndressedResponse g γ F φ m w r) r) :
    QBFLoadedMode R D F (fun r => qBFJacobiPotential γ D F φ (fun x => qBFQuarticCurvature g (φ x)) r*w r) w := by
  refine ⟨W,?_⟩
  intro r p
  have S := ((A.lapse r p).fun_mul (H r p)).fun_add
    ((A.weight_diff p).hasDerivAt.fun_mul (W r p).hasDerivAt)
  have E : qBFRadialMomentum D F w =ᶠ[𝓝 r] (fun t =>
    D t*qUndressedDelta F φ m w t+qBFBackreactionWeight γ D F φ t*w t) := by
    filter_upwards [Ioi_mem_nhds p] with t T using qUndressed_neutral_split (N t T)
  apply (S.congr_of_eventuallyEq E).congr_deriv
  unfold qUndressedResponse qBFJacobiPotential
  unfold qBFBackreactionWeight qBFRadialMomentum qUndressedP
  ring

#print axioms qAreal_undressed_jet
#print axioms neutral_undressed_to_jacobi
end
end AdS4CFT3.Scalar.Thermal
