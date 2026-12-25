import AdS4CFT3.MellinOddKKAllDepthNormalizedPhysicalSpectrum
/-!
# Original tree primary relative to its own leading physical charge

The large spin-length head ladders cancel exactly. The normalized
all-depth primary coefficient is converted into the ordinary
tree spectrum by a short Ward-head ratio. The leading normalized
source is proved to be one at arbitrary p>1; no low-order
numerical table enters this conversion.
-/
namespace AdS4CFT3.MellinOddKKAllDepthRelativePrimary
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKChargeReadout (ward₀ head₀ spectrum a₀ B₀)
open MellinOddKKAllDepthNormalizedPhysicalSpectrum (coefficient spectrum_exact)
noncomputable section

def headRatio (p:ℚ) (q J:ℕ):ℚ:=
    ward₀ (p+2*q) J/(16^q*ward₀ p J)

theorem heads {p:ℚ} (hp:1<p) (q J:ℕ):
    head₀ p q J=head₀ p 0 J*headRatio p q J:=by
  have W:ward₀ p J≠0:=(MellinOddKKFiniteWardWindow.ward_pos hp J).ne'
  have Z:ward₀ p 0≠0:=(MellinOddKKFiniteWardWindow.ward_pos hp 0).ne'
  unfold head₀ headRatio
  rw [show 2*q+J=J+2*q by omega,pow_add,pow_mul,show (4:ℚ)^2=16 by norm_num]
  simp only [Nat.cast_zero,mul_zero,add_zero,zero_add]
  field_simp [W,Z] <;> ring

theorem coefficient_zero (p l:ℕ) (hp:1<(p:ℚ)):coefficient p 0 l=1:=by
  rw [coefficient]
  unfold MellinOddKKAllBarePoleCoefficients.normalized
    MellinOddKKAllBarePoleCoefficients.bare MellinOddKKAllBarePoleCoefficients.coeff
    MellinOddKKRelativeWeightShiftProducts.radialProduct MellinOddKKSpinFactoredSource.ratio
  norm_num [poch]
  have B:0<B₀ p:=by unfold B₀;linarith
  field_simp [B.ne']

def gain (p q l:ℕ):ℚ:=coefficient p q l/headRatio p q (2*l)

theorem actual (p q l:ℕ) (hp:1<(p:ℚ)):
    spectrum p q l=spectrum p 0 l*gain p q l:=by
  rw [spectrum_exact p q l hp,spectrum_exact p 0 l hp,coefficient_zero p l hp,heads hp]
  unfold gain
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

#print axioms actual
end
end AdS4CFT3.MellinOddKKAllDepthRelativePrimary
