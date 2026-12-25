import AdS4CFT3.D4FluxActualScalarCubicAngularSelection
import AdS4CFT3.D4FluxActualHaarAmbientGradientEnergy

/-! # Exact derivative insertion in the true scalar angular cubic vertex

The actual Cartesian product Laplacian on two homogeneous harmonic
polynomials is twice the ambient gradient contraction. The genuine
self-adjoint angular Casimir then moves the angular derivatives to
the outgoing harmonic, yielding the coefficient
[(a+b)(a+b+6)−c(c+6)]/2. Subtract the normal Euler derivative
product ab to get the true intrinsic round-sphere derivative
vertex [a(a+6)+b(b+6)−c(c+6)]/2 times the actual scalar cubic
overlap. This is valid for all harmonic degrees and polarizations.
It is the internal derivative factor, not a full reduced
supergravity interaction normalization. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualScalarCubicDerivativeVertex
open D4FluxAmbientFormOscillator (Axis euler lap)
open D4FluxActualAmbientExteriorForms (P actual)
open D4FluxActualTensorPolynomialTT
open D4FluxActualTensorHaarHarmonicLayers (scalarRep scalar_harmonic_embed)
open D4FluxActualHaarHarmonicOrthogonality (casimir_symmetric harmonic_casimir)
open D4FluxAmbientScalarOrbitalCasimir (casimir casimir_identity)
open D4FluxActualHaarFormHilbertRestriction (restrict restrict_radius)
open D4FluxActualScalarHarmonicTop (r2 scalarRep_r2)
open D4FluxActualHaarFormGradientAdjoint (projectedDerivative)
open D4FluxRaritaActualEulerHomogeneity (scalarEuler homogeneous_iff)
open MvPolynomial
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
def ambientDot (f g:P):P:=∑i:Axis,pderiv i f*pderiv i g
def tangentDot (f g:P):P:=∑i:Axis,projectedDerivative i f*projectedDerivative i g
def lambda (n:ℕ):ℂ:=(n:ℂ)*(n+6)
def overlap (f g h:P):ℂ:=inner ℂ (scalarRep h) (scalarRep (f*g))
theorem lap_product {a b:ℕ} {f g:P} (hf:scalarHarmonic a f) (hg:scalarHarmonic b g):
    scalarLap (f*g)=(2:ℂ) • ambientDot f g:=by
  rw [scalarLap_apply]
  have H(i:Axis):pderiv i (pderiv i (f*g))=
      pderiv i (pderiv i f)*g+f*pderiv i (pderiv i g)+2*(pderiv i f*pderiv i g):=by
    simp only [pderiv_mul,map_add];ring
  simp_rw [H]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,
    ←scalarLap_apply,←scalarLap_apply,hf.2,hg.2,zero_mul,mul_zero,add_zero,zero_add,
    ←Finset.mul_sum]
  rw [ambientDot,smul_eq_C_mul,show C (2:ℂ)=(2:P) from map_ofNat _ _]
theorem casimir_product {a b c:ℕ} {f g h:P}
    (hf:scalarHarmonic a f) (hg:scalarHarmonic b g) (hh:scalarHarmonic c h):
    inner ℂ (scalarRep h) (scalarRep (scalarLap (f*g)))=
      (lambda (a+b)-lambda c)*overlap f g h:=by
  have E:scalarEuler (f*g)=((a+b:ℕ):ℂ) • (f*g):=
    (homogeneous_iff _ _).mpr (((homogeneous_iff _ _).mp hf.1).mul ((homogeneous_iff _ _).mp hg.1))
  have A:=casimir_symmetric 0 (scalarEmbed h) (scalarEmbed (f*g))
  have H:euler actual (scalarEmbed (f*g))=((a+b:ℕ):ℂ) • scalarEmbed (f*g):=by
    rw [scalarEmbed_euler,E,map_smul]
  rw [harmonic_casimir ((scalar_harmonic_embed _ _).mp hh),casimir_identity] at A
  simp only [H,map_smul] at A
  -- The radius square is one on the actual sphere.
  rw [scalarEmbed_lap] at A
  simp only [map_sub,map_smul,restrict_radius,inner_sub_right,inner_smul_right,
    inner_smul_left,smul_smul] at A
  change (starRingEnd ℂ) (-((c:ℂ)*(c+6)))*overlap f g h=
    inner ℂ (scalarRep h) (scalarRep (scalarLap (f*g)))-
    (((a+b:ℕ):ℂ)*((a+b:ℕ):ℂ))*overlap f g h-
    ((6:ℂ)*((a+b:ℕ):ℂ))*overlap f g h at A
  simp only [map_neg,map_mul,map_add,map_natCast,map_ofNat] at A
  unfold lambda;linear_combination -A
theorem ambient_derivative_overlap {a b c:ℕ} {f g h:P}
    (hf:scalarHarmonic a f) (hg:scalarHarmonic b g) (hh:scalarHarmonic c h):
    inner ℂ (scalarRep h) (scalarRep (ambientDot f g))=
      ((lambda (a+b)-lambda c)/2)*overlap f g h:=by
  have E:=casimir_product hf hg hh
  rw [lap_product hf hg,map_smul,inner_smul_right] at E
  linear_combination E/2
theorem tangent_dot_polynomial {a b:ℕ} {f g:P} (hf:scalarHarmonic a f)
    (hg:scalarHarmonic b g):
    tangentDot f g=ambientDot f g-(2*(a:ℂ)*b) • (f*g)+((a:ℂ)*b) • (r2*(f*g)):=by
  unfold tangentDot projectedDerivative
  rw [hf.1,hg.1]
  simp only [smul_eq_C_mul]
  have E(i:Axis):(pderiv i f-X i*(C (a:ℂ)*f))*(pderiv i g-X i*(C (b:ℂ)*g))=
      pderiv i f*pderiv i g-C (b:ℂ)*g*(X i*pderiv i f)-
        C (a:ℂ)*f*(X i*pderiv i g)+(C (a:ℂ)*C (b:ℂ)*f*g)*(X i*X i):=by ring
  simp_rw [E,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
  change ambientDot f g-C (b:ℂ)*g*scalarEuler f-C (a:ℂ)*f*scalarEuler g+
    (C (a:ℂ)*C (b:ℂ)*f*g)*r2=_
  rw [hf.1,hg.1,smul_eq_C_mul,smul_eq_C_mul]
  simp only [map_mul,map_ofNat]
  ring
theorem true_intrinsic_derivative_vertex {a b c:ℕ} {f g h:P}
    (hf:scalarHarmonic a f) (hg:scalarHarmonic b g) (hh:scalarHarmonic c h):
    inner ℂ (scalarRep h) (scalarRep (tangentDot f g))=
      ((lambda a+lambda b-lambda c)/2)*overlap f g h:=by
  rw [tangent_dot_polynomial hf hg,map_add,map_sub,map_smul,map_smul,scalarRep_r2,
    inner_add_right,inner_sub_right,inner_smul_right,inner_smul_right,
    ambient_derivative_overlap hf hg hh]
  change ((lambda (a+b)-lambda c)/2)*overlap f g h-
    (2*(a:ℂ)*b)*overlap f g h+((a:ℂ)*b)*overlap f g h=_
  unfold lambda;push_cast;ring
end AdS4CFT3.D4FluxActualScalarCubicDerivativeVertex
#print axioms AdS4CFT3.D4FluxActualScalarCubicDerivativeVertex.true_intrinsic_derivative_vertex
