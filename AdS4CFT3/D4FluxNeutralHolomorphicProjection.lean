import AdS4CFT3.D4FluxNeutralAngularCompression

/-! # Degree-q lens scalar orthogonal projection as a differential operator

For all homogeneous ABJM invariant polynomials and all their angular
test functions, multiplication by z†Az and the explicitly projected
degree-q polynomial have the same probability-L² pairing. Uniqueness
is within the entire holomorphic eigenspace. This refers to the
angular scalar harmonic part alone, not to a normalized three-point
correlator after radial integration or nonlinear KK field reduction.
The compatibility with the gauge-theory holomorphic polynomial uses
the established single-brane invariant-ring realization. -/
noncomputable section
namespace AdS4CFT3.D4FluxNeutralHolomorphicProjection
open Gravity ABJM MeasureTheory
open scoped ComplexConjugate
open HarmonicNorm (lensProbability)
open D4FluxNeutralLensDifferential (generator withTrace trace_free degree_preserved)
open D4FluxNeutralLensSource (source)
open D4FluxHolomorphicLensPacket (Level Packet packet basis admissible poly invariant coeffs restriction complete)
open D4FluxNeutralAngularCompression (output response all_tests)
theorem scalar {q:ℕ} {P:Coordinates} (h:P.IsHomogeneous q) (c:ℂ):
    (MvPolynomial.C c*P).IsHomogeneous q := by
  rw [←MvPolynomial.smul_eq_C_mul];exact (MvPolynomial.homogeneousSubmodule (Fin 4) ℂ q).smul_mem c h
theorem homogeneous {q:ℕ} {P:Coordinates} (h:P.IsHomogeneous q) (M:ColorMatrix 4):
    (withTrace M P).IsHomogeneous q := by
  change _∈MvPolynomial.homogeneousSubmodule (Fin 4) ℂ q
  apply Submodule.add_mem
  · apply Submodule.sum_mem;intro i _;apply Submodule.sum_mem;intro j _
    exact scalar (degree_preserved h i j) (M i j)
  · exact scalar h _
def polynomial (q:ℕ) (M:ColorMatrix 4) (P:Coordinates):Coordinates:=
  MvPolynomial.C ((q:ℂ)+4)⁻¹*withTrace M P
def projection {k q:ℕ} [NeZero k] (K:k∣q) (M:ColorMatrix 4)
    (P:homogeneousInvariants k q):homogeneousInvariants k q:=
  ⟨polynomial q M P.val,by
    have lift (p:Coordinates) (h:p.IsHomogeneous q):p∈homogeneousInvariants k q:=by
      rw [homogeneousInvariants_eq,if_pos K];exact h
    exact lift _ (scalar (homogeneous P.property.1 M) _)⟩
theorem when_traceless {k q:ℕ} [NeZero k] (K:k∣q) (M:ColorMatrix 4) (H:Matrix.trace M=0) (P:homogeneousInvariants k q):
    (projection K M P).val=MvPolynomial.C ((q:ℂ)+4)⁻¹*
       (∑i,∑j,MvPolynomial.C (M i j)*(MvPolynomial.X j*MvPolynomial.pderiv i P.val)) := by
  change MvPolynomial.C _*withTrace M P.val=_;rw [trace_free M H];rfl
theorem coefficients {k q:ℕ} [NeZero k] (K:k∣q) (M:ColorMatrix 4) (P:homogeneousInvariants k q):
    coeffs (projection K M P)=output M (coeffs P) := by
  have E:poly (coeffs P)=P.val:=congrArg Subtype.val (complete K P)
  funext b
  change (MvPolynomial.C _*withTrace M P.val).coeff _=_
  rw [MvPolynomial.coeff_C_mul,output,E,div_eq_mul_inv,mul_comm]
theorem restrict {k q:ℕ} [NeZero k] (K:k∣q) (P:homogeneousInvariants k q):
    lensRestriction k q P=packet K (coeffs P) := by
  rw [←restriction,complete]
theorem project_against_all {k q:ℕ} [NeZero k] (K:k∣q) (M:ColorMatrix 4) (P Q:homogeneousInvariants k q):
    (∫x,source k M x*lensRestriction k q P x*conj (lensRestriction k q Q x) ∂lensProbability k)=
    (∫x,lensRestriction k q (projection K M P) x*conj (lensRestriction k q Q x) ∂lensProbability k) := by
  simp only [restrict K,coefficients];exact all_tests K M (coeffs P) (coeffs Q)
theorem unique {k q:ℕ} [NeZero k] (K:k∣q) (M:ColorMatrix 4) (P R:homogeneousInvariants k q):
    (∀b:Level q,(∫x,source k M x*lensRestriction k q P x*conj (basis K b x) ∂lensProbability k)=
      (∫x,lensRestriction k q R x*conj (basis K b x) ∂lensProbability k)) ↔ R=projection K M P := by
  simp only [restrict K,response]
  rw [←coefficients K M P]
  exact (D4FluxHolomorphicLensPacket.dictionary K).symm.injective.eq_iff
end AdS4CFT3.D4FluxNeutralHolomorphicProjection
#print axioms AdS4CFT3.D4FluxNeutralHolomorphicProjection.project_against_all
#print axioms AdS4CFT3.D4FluxNeutralHolomorphicProjection.unique
