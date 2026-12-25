import AdS4CFT3.ThermalHairPolarAngularWave
import AdS4CFT3.ThermalHairPolarReducedWave
import AdS4CFT3.ThermalHairPolarCurvatureBalance

/-!
# The actual finite-hair longitudinal scalar and angular wave rows

On the same g,γ,a branch the actual KG and angular-trace Einstein
equations, after the mixed constraints, are jointly equivalent to a
coupled two-row system for u and C with the remaining orbit metric H.
The scalar has its true V″ and backreaction; the geometry row has the
compact K=−1 curvature shift. This statement does not discard the
remaining orbit Einstein equations or claim quasinormal stability.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal
open Set Filter
open scoped Topology

def QLongitudinalRaw (g γ : ℝ) (D S φ : ℝ→ℝ) (H J C u : ℝ→ℂ) (z : ℂ) (lam r : ℝ) :=
  Polar.rawKG D S (deriv φ) u (fun t=>(D t:ℂ)/(S t:ℂ)*H t) (fun t=>(D t:ℂ)*J t)
    (fun t=>2*C t) z lam (qPotentialD g (φ r)) (Polar.profileMass g (φ r)) r=0 ∧
  Polar.rawAngular D S H J C u z γ lam (qPolarMultiplier g γ φ r) (qPotentialD g (φ r)) r=0

def QLongitudinalReduced (g γ : ℝ) (D S φ : ℝ→ℝ) (H C u : ℝ→ℂ) (z : ℂ) (lam r : ℝ) :=
  Polar.reducedKG D S (deriv φ) H u z γ lam (qPotentialD g (φ r)) (Polar.profileMass g (φ r)) r=0 ∧
  Polar.reducedAngular D S (deriv φ) H C u z γ lam (qPotentialD g (φ r)) r=0

/-- Minimal regularity of the two wave rows away from the horizon.
This imposes neither either wave equation nor any source or UV falloff. -/
structure QLongitudinalRegular (R : ℝ) (S : ℝ→ℝ) (H C u : ℝ→ℂ) : Prop where
  Hdiff : ∀ r,R<r → DifferentiableAt ℝ H r
  Cdiff : ∀ r,R<r → DifferentiableAt ℝ C r
  Cmomentum : ∀ r,R<r → DifferentiableAt ℝ (Polar.polarMomentum S C) r
  umomentum : ∀ r,R<r → DifferentiableAt ℝ (Polar.polarMomentum S u) r

theorem qLongitudinal_pair_equivalence {g γ R : ℝ} {D S φ : ℝ→ℝ} {H J C u : ℝ→ℂ} {z : ℂ}
    (A : QPolarBackData g γ R D S φ)
    (M : Polar.MomentumConstraints R γ D S (deriv φ) z H J C u) (G : QLongitudinalRegular R S H C u)
    (lam : ℝ) {r : ℝ} (er : R<r) :
    QLongitudinalRaw g γ D S φ H J C u z lam r ↔ QLongitudinalReduced g γ D S φ H C u z lam r := by
  have k:=Polar.reduced_KG_from_full M er (fun t e=>(A.lapse t e).ne') (fun t e=>(A.speed t e).ne')
    (A.lapseSmooth r er) (A.speedSmooth r er) (G.Hdiff r er) (G.Cdiff r er) (G.umomentum r er)
    (A.kg r er) lam (Polar.profileMass g (φ r))
  have c:=Polar.reduced_angular_from_full (lam:=lam) (vp:=qPotentialD g (φ r)) M er (A.lapse r er).ne'
    (A.lapseSmooth r er) (A.speedSmooth r er) (G.Hdiff r er) (G.Cdiff r er) (G.Cmomentum r er)
    (A.angular r er)
  unfold QLongitudinalRaw QLongitudinalReduced
  rw [k,c,neg_eq_zero]

theorem actual_ordered_coupled_longitudinal_rows (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝 0,
    let R:=qTR g γ a; let D:=qThermalHessianD g γ a; let F:=qThermalHessianF g γ a
    let S:=qArealSpeed D F; let φ:=qThermalHessianPhi g γ a
    ∀ (z : ℂ) (lam : ℝ) (H J C u : ℝ→ℂ),
      Polar.MomentumConstraints R γ D S (deriv φ) z H J C u →
      QLongitudinalRegular R S H C u → ∀ r,R<r →
      (QLongitudinalRaw g γ D S φ H J C u z lam r ↔ QLongitudinalReduced g γ D S φ H C u z lam r) := by
  filter_upwards [actual_ordered_polar_background g γ] with a A
  dsimp only
  intro z lam H J C u M G r e
  exact qLongitudinal_pair_equivalence A M G lam e

#print axioms actual_ordered_coupled_longitudinal_rows
end AdS4CFT3.Scalar.Thermal
