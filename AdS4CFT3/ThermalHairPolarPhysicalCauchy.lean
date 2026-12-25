import AdS4CFT3.ThermalHairPolarExteriorMatrix
import AdS4CFT3.ThermalHairPolarTransferIsomorphism
import AdS4CFT3.ThermalHairPolarOrderedEvolution

/-!
# Genuine Cauchy existence, uniqueness and four-dimensional transfer

Every admissible compact-harmonic datum at one *interior* point extends
through the entire open ordered black-hole exterior and gives the full
projected Einstein–KG equations. Transfer is an isomorphism between the
actual four-dimensional constraint hyperplanes, in either radial
direction. Smooth ingoing and normalizable endpoints are not imposed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Hamilton
open Set Filter
open scoped Topology

def admissible (g γ lam : ℝ) (D S φ : ℝ→ℝ) (z : ℂ) (c : ℝ) :=
  LinearMap.ker (initialForm (coeffOn g γ lam D S φ z c))

def physicalEvolution (g γ lam : ℝ) (D S φ : ℝ→ℝ) (z : ℂ) (c : ℝ) (v : Vec) :=
  Series.evolution (evolutionOperator g γ lam D S φ z) c v

variable {g γ R lam : ℝ} {D S φ : ℝ→ℝ} {z : ℂ} {c r : ℝ}

theorem physical_jet (A : QPolarBackData g γ R D S φ) (Z : ∀ r,R<r → 0<qOrbitSlope D S r)
    (P : ∀ r,R<r → DifferentiableAt ℝ φ r) (PP : ∀ r,R<r → DifferentiableAt ℝ (deriv φ) r)
    (hc : R<c) (W : Vec) (hr : R<r) :
    let w:=physicalEvolution g γ lam D S φ z c W
    HasDerivAt w (dyn g γ lam D S φ z r (w r)) r := by
  exact (Series.evolution_jet (operator_continuous_radius A Z P PP z) hc W hr).congr_deriv (original_matrix ..)

theorem physical_unique (A : QPolarBackData g γ R D S φ) (Z : ∀ r,R<r → 0<qOrbitSlope D S r)
    (P : ∀ r,R<r → DifferentiableAt ℝ φ r) (PP : ∀ r,R<r → DifferentiableAt ℝ (deriv φ) r)
    (hc : R<c) {W : Vec} {w : ℝ→Vec}
    (J : ∀ r,R<r → HasDerivAt w (dyn g γ lam D S φ z r (w r)) r) (ini : w c=W) (hr : R<r) :
    w r=physicalEvolution g γ lam D S φ z c W r := by
  have op:=operator_continuous_radius (lam:=lam) A Z P PP z
  exact Series.evolution_unique op hc (fun t h=>(J t h).congr_deriv (original_matrix ..).symm)
    (fun t h=>Series.evolution_jet op hc W h) (ini.trans (Series.evolution_initial _ _ _).symm) hr

theorem preserved (A : QPolarBackData g γ R D S φ) (Z : ∀ r,R<r → 0<qOrbitSlope D S r)
    (P : ∀ r,R<r → DifferentiableAt ℝ φ r) (PP : ∀ r,R<r → DifferentiableAt ℝ (deriv φ) r)
    (hc : R<c) (hr : R<r) {W : Vec} (h : W∈admissible g γ lam D S φ z c) :
    physicalEvolution g γ lam D S φ z c W r∈admissible g γ lam D S φ z r := by
  let w:=physicalEvolution g γ lam D S φ z c W
  have eq:einsteinCurrent g γ lam D S φ z w c=0:=by
    change contracted _ (Series.evolution _ _ _ _)=0
    rw [Series.evolution_initial];exact h
  have J:=current_transport (lam:=lam) (z:=z) (w:=w) A Z P PP (fun t e=>physical_jet A Z P PP hc W e) hc hr
  change einsteinCurrent g γ lam D S φ z w r=0
  change einsteinCurrent g γ lam D S φ z w r=_*einsteinCurrent g γ lam D S φ z w c at J
  rw [J,eq,mul_zero]

def admissibleTransfer (A : QPolarBackData g γ R D S φ) (Z : ∀ r,R<r → 0<qOrbitSlope D S r)
    (P : ∀ r,R<r → DifferentiableAt ℝ φ r) (PP : ∀ r,R<r → DifferentiableAt ℝ (deriv φ) r)
    (hc : R<c) (hr : R<r) : admissible g γ lam D S φ z c ≃ₗ[ℂ] admissible g γ lam D S φ z r where
  toFun w:=⟨physicalEvolution g γ lam D S φ z c w r,preserved A Z P PP hc hr w.2⟩
  invFun w:=⟨physicalEvolution g γ lam D S φ z r w c,preserved A Z P PP hr hc w.2⟩
  left_inv w:=by apply Subtype.ext;exact (Series.transfer (operator_continuous_radius A Z P PP z) hc hr).left_inv w.1
  right_inv w:=by apply Subtype.ext;exact (Series.transfer (operator_continuous_radius A Z P PP z) hc hr).right_inv w.1
  map_add' v w:=by apply Subtype.ext;exact Series.evolution_add (operator_continuous_radius A Z P PP z) hc hr _ _
  map_smul' a w:=by apply Subtype.ext;exact Series.evolution_smul (operator_continuous_radius A Z P PP z) hc hr _ _

theorem physical_cauchy (A : QPolarBackData g γ R D S φ) (Z : ∀ r,R<r → 0<qOrbitSlope D S r)
    (P : ∀ r,R<r → DifferentiableAt ℝ φ r) (PP : ∀ r,R<r → DifferentiableAt ℝ (deriv φ) r)
    (hc : R<c) {W : Vec} (h : W∈admissible g γ lam D S φ z c) :
    let w:=physicalEvolution g γ lam D S φ z c W
    w c=W ∧ (∀ r,R<r → HasDerivAt w (dyn g γ lam D S φ z r (w r)) r) ∧
    SliceEquations g γ R lam D S φ z (fun t=>w t 0) (fun t=>w t 1) (fun t=>w t 2) (fun t=>w t 3) ∧
    ∀ v : ℝ→Vec,(∀ t,R<t → HasDerivAt v (dyn g γ lam D S φ z t (v t)) t) → v c=W →
      EqOn v w (Ioi R) := by
  dsimp only
  have J:=fun r (e : R<r)=>physical_jet (lam:=lam) (z:=z) A Z P PP hc W e
  refine ⟨Series.evolution_initial _ _ _,J,reconstructed_slice A Z P PP J hc ?_,?_⟩
  · change contracted _ (Series.evolution _ _ _ _)=0
    rw [Series.evolution_initial];exact h
  · exact fun v V i r e=>physical_unique A Z P PP hc V i e

#print axioms physical_cauchy
end AdS4CFT3.Scalar.Thermal.Polar.Hamilton
