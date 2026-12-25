import AdS4CFT3.Dictionary
import AdS4CFT3.GlobalSpectrum

/-!
# Matching CFT descendant labels to actual normalizable separated bulk radial modes

This bridges the degree/weight counting and the radial ODE modules. For each
CFT PBW label of a scalar primary without null relations (Δ>1/2), it supplies
a normalized polynomial in the global radial Klein–Gordon solution at frequency
ω=Δ+k and verifies the finite radial norm. Conversely, adding these witnesses
to the labeled mode sector preserves the exact magnetic-weight multiplicities.

This counts witnessed labels. It does not prove completeness of a self-adjoint
radial operator, construct spherical harmonics, distinguish m by radial
functions, or assert an SO(3)-equivariant Hilbert-space isomorphism.
-/

namespace AdS4CFT3.SpectralBridge

open MeasureTheory Polynomial
open Dictionary GlobalSpectrum
open scoped Polynomial

/-- A nonzero polynomial branch witness in the original global coordinate
and a finite radial KG norm in x=sin²ρ. -/
structure Witness (Δ ω : ℝ) (b : Mode) (p : ℝ[X]) : Prop where
  normalized : p.coeff 0 = 1
  leading : p.coeff b.radial ≠ 0
  truncated : ∀ i, b.radial < i → p.coeff i = 0
  equation : ∀ ρ : ℝ, Real.sin ρ ≠ 0 → Real.cos ρ ≠ 0 →
    rhoOperator Δ ω b.spin
      (fun t => prefactor Δ b.spin (radialX t) * p.eval (radialX t)) ρ = 0
  finiteNorm : IntervalIntegrable (normWeight Δ b.spin p) volume 0 1

/-- No polynomial, frequency or integrability premise is postulated. -/
theorem mode_has_witness {Δ : ℝ} (hΔ : 1/2 < Δ) (b : Mode) :
    ∃ p : ℝ[X], Witness Δ (Δ+(b.level:ℝ)) b p := by
  have hΔ0 : 0 < Δ := by linarith
  have hp : 0 < paramB Δ (Δ+b.level) b.spin := by unfold paramB; positivity
  have hω : Δ+(b.level:ℝ) = Δ+(b.spin:ℝ)+2*(b.radial:ℝ) := by simp [Mode.level]; ring
  obtain ⟨p,hn,hl,ht,he⟩ := global_mode_original_coordinate hp hω
  exact ⟨p, hn, hl, ht, he, mode_radial_normalizable Δ b.spin p hΔ⟩

/-- Every boundary monomial yields a witnessed bulk normal mode at the
same energy and torus weight. -/
theorem descendant_realized {Δ : ℝ} (hΔ : 1/2 < Δ) (d : Desc) :
    (toBulk d).weight = d.weight ∧ ∃ p : ℝ[X], Witness Δ (Δ+(d.level:ℝ)) (toBulk d) p := by
  refine ⟨mode_weight_eq d, ?_⟩
  rw [← mode_level_eq d]
  exact mode_has_witness hΔ _

/-- Count only mode labels for which the exhibited radial function actually
exists and has finite norm at the proposed boundary energy. -/
def RealizedSector (Δ : ℝ) (k : ℕ) (w : ℤ) :=
  {b : BulkSector k w // ∃ p : ℝ[X], Witness Δ (Δ+(k:ℝ)) b.val p}

def realizedEquiv {Δ : ℝ} (hΔ : 1/2 < Δ) (k : ℕ) (w : ℤ) :
    BulkSector k w ≃ RealizedSector Δ k w where
  toFun b := ⟨b, by simpa only [b.property.1] using mode_has_witness hΔ b.val⟩
  invFun b := b.val
  left_inv _ := rfl
  right_inv _ := rfl

/-- Precise multiplicity of the witnessed labels, with no spectral
completeness claim: M=0 if |w|>k, else floor((k−|w|)/2)+1. -/
theorem witnessed_multiplicity {Δ : ℝ} (hΔ : 1/2 < Δ) (k : ℕ) (w : ℤ) :
    Nat.card (RealizedSector Δ k w) = sectorMultiplicity k w :=
  (Nat.card_congr (realizedEquiv hΔ k w).symm).trans (bulk_multiplicity k w)

#print axioms descendant_realized
#print axioms witnessed_multiplicity
end AdS4CFT3.SpectralBridge

